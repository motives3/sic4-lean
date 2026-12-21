import Sic4.AnchorErrorsConcreteBlocks
import Sic4.AnchorErrorsSlotOutput

/-!
# Replay of a shared graph reduction modulo permutation and reversal

A reference maps the requested graph to the stored representative.
The inverse map recovers the key in the caller's coordinates. The same
operation applies to both an internal dependency and a final root.
-/
namespace Sic4.Anchor.Replay.GraphTrace
open Elim Slots

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

/-- All three tables are indexed from one. The entries of the second
and third tables are unsigned little-endian words. -/
structure Tape where
  dict : ℕ → Stored
  nodes : ℕ → ℕ
  rows : ℕ → ℕ

def address (ptr : ℕ) := ptr % 2097152
def ordinal (ptr : ℕ) := (ptr >>> 21) % 8192
def reversed (ptr : ℕ) := ((ptr >>> 34) % 2) == 1

def lengthOf (w : ℕ) := (w >>> 144) % 32
def holes (w : ℕ) := (w >>> 149) % 8
def opcode (w : ℕ) := (w >>> 152) % 256
def arg (w j : ℕ) : V := Fin.ofNat 7 ((w >>> (160+3*j)) % 8)
def left (w : ℕ) := (w >>> 192) % 1099511627776
def right (w : ℕ) := w >>> 232

def terms (w : ℕ) := Concrete.terms (w % 256) (w >>> 8)
def row (T : Tape) (w : ℕ) := terms (T.rows ((w >>> 176) % 65536))

def edges (w : ℕ) : Edges := arcs 7 w (lengthOf w)
def entry (T : Tape) (w : ℕ) : Slots.Record :=
  ⟨key (edges w) (holes w), row T w⟩

/-- The order map in the pointer goes from requested to stored labels. -/
def restore (ptr : ℕ) (E : Edges) : Edges :=
  if ptr >>> 21 = 0 then E
  else act (movement 7 (ordinal ptr)).symm (reversed ptr) E

def output (T : Tape) (ptr : ℕ) : Slots.Record :=
  let w := T.nodes (address ptr)
  ⟨key (restore ptr (edges w)) (holes w), row T w⟩

private theorem undo (p : Equiv.Perm V) (r : Bool) (E : Edges) :
    act p r (act p.symm r E) = E := by
  induction E with
  | nil => cases r <;> rfl
  | cons e E ih =>
    cases e
    cases r <;> simp [act] at ih ⊢ <;> exact ih

variable {T : Tape} {S : SIC} {x : ℕ → ℝ}

theorem output_good (ptr : ℕ) (h : Good x S (entry T (T.nodes (address ptr)))) :
    Good x S (output T ptr) := by
  unfold output restore
  split
  · exact h
  · refine reuse (u := entry T (T.nodes (address ptr))) _ (movement 7 (ordinal ptr)) (reversed ptr) h rfl ?_
    simp only [entry,undo,key]

/-- An empty reference is valid only for a key whose value is known to
vanish. It also makes reference decoding total on invalid words. -/
def empty : Slots.Record := ⟨key [] 7,[]⟩

private theorem empty_good : Good x S empty := small (by decide)

def seed (T : Tape) (ptr e : ℕ) : Slots.Record :=
  let g := address ptr
  if h : (T.dict g).size ≤ 7 ∧ e ≤ 7-(T.dict g).size then
    Concrete.seed T.dict g e h.1
  else empty

theorem seed_good (T : Tape) (ptr e : ℕ) (S : SIC) :
    Good (moments T.dict S) S (seed T ptr e) := by
  dsimp only [seed]
  split
  · rename_i h
    exact Concrete.seed_good _ _ _ h.1 h.2 S
  · exact empty_good

def read (T : Tape) (i w ptr : ℕ) : Slots.Record :=
  if opcode w = 5 then seed T ptr (arg w 0).val
  else if 0 < address ptr ∧ address ptr < i then output T ptr
  else empty

/-- Encode the contacts after the two edges of the distinguished
digon have been removed. The local rule checks the resulting segment. -/
def segment (w : ℕ) (z i : V) : Segment :=
  let touching := (edges w).filter fun p => p.1 == z || p.2 == z
  let c := (touching.erase (z,i)).erase (i,z)
  ⟨c.foldr (fun p t => p.1.val + 8*p.2.val + (t <<< 6)) 0, c.length⟩

def action (w : ℕ) : Op ℕ :=
  let a := arg w
  match opcode w with
  | 0 => .short
  | 1 => .loop (a 0) (left w)
  | 2 => .one (a 0) (a 1) (a 2) (left w)
  | 3 => .two (a 0) (a 1) (a 2) (a 3) (a 4) (left w) (right w)
  | 4 => .pair (a 0) (a 1) (segment w (a 0) (a 1)) (left w) (right w)
  | _ => .reuse ⟨w,lengthOf w⟩ (ordinal (left w)) (reversed (left w)) (left w)

def prior (i ptr : ℕ) : Bool := decide (0 < address ptr ∧ address ptr < i)

def legal (i w : ℕ) : Bool :=
  match opcode w with
  | 0 => true
  | 1 | 2 => prior i (left w)
  | 3 | 4 => prior i (left w) && prior i (right w)
  | 5 => true
  | _ => false

def check (T : Tape) (i : ℕ) : Bool :=
  let w := T.nodes i
  legal i w && verify 32 (entry T w) (read T i w) (action w)

/-- Check a finite one-based prefix, with no hypothesis about the SIC. -/
def Ready (T : Tape) (n : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ n → check T j = true

theorem checked (T : Tape) (S : SIC) (i : ℕ)
    (ih : ∀ j, 0 < j → j < i → Good (moments T.dict S) S (entry T (T.nodes j)))
    (ok : check T i = true) :
    Good (moments T.dict S) S (entry T (T.nodes i)) := by
  unfold check at ok
  refine verify_sound (read := read T i (T.nodes i)) ?_ (action (T.nodes i)) (Bool.and_eq_true_iff.mp ok).2
  intro ptr
  unfold read
  split
  · exact seed_good _ _ _ _
  · split
    · rename_i h
      exact output_good ptr (ih _ h.1 h.2)
    · exact empty_good

theorem Ready.good {n : ℕ} (h : Ready T n) (S : SIC) (ptr : ℕ)
    (lo : 0 < address ptr) (hi : address ptr ≤ n) :
    Good (moments T.dict S) S (output T ptr) := by
  apply output_good
  generalize address ptr = i at lo hi ⊢
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact checked T S i (fun j hj lt => ih j lt hj (lt.le.trans hi)) (h _ lo hi)

end Sic4.Anchor.Replay.GraphTrace
