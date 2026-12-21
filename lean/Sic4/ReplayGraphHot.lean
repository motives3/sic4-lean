import Sic4.ReplayGraphKeys

/-! Specializations of the two frequent reduction rules. The equality
with the original checker permits freely mixing batch sizes. -/
namespace Sic4.Anchor.Replay.GraphTrace
open Elim Slots

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false

private def pairAt (w : ℕ) : Pair :=
  (Fin.ofNat 7 (w % 8), Fin.ofNat 7 ((w >>> 3) % 8))

private theorem first (k w : ℕ) :
    arcs 7 w (k+1) = pairAt w :: arcs 7 (w >>> 6) k := by
  rw [arcs,List.ofFn_succ]
  congr 1
  unfold arcs
  refine congrArg List.ofFn ?_
  funext j
  rw [Fin.val_succ,Nat.mul_succ,Nat.add_comm (6*j.val) 6,Nat.add_assoc,
      Nat.shiftRight_add,Nat.shiftRight_add]

def incident (z : V) : ℕ → ℕ → Edges
  | 0, _ => []
  | k+1, w =>
    let tail := incident z k (w >>> 6)
    if vertex w == z.val || vertex (w >>> 3) == z.val then pairAt w :: tail else tail

theorem incident_eq (z : V) (k w : ℕ) :
    incident z k w = (arcs 7 w k).filter (fun p => p.1 == z || p.2 == z) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [incident,first,List.filter_cons,ih]
    have be (a b : V) : (a == b) = (a.val == b.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,Fin.ext_iff]
    rw [be (pairAt w).1,be (pairAt w).2]
    rfl

def contacts (w : ℕ) (z i : V) : Segment :=
  let c := ((incident z (lengthOf w) w).erase (z,i)).erase (i,z)
  ⟨c.foldr (fun p t => p.1.val + 8*p.2.val + (t <<< 6)) 0, c.length⟩

theorem contacts_eq (w : ℕ) (z i : V) : contacts w z i = segment w z i := by
  simp only [contacts,incident_eq,segment,edges]

def keyMatches (x y : Key) : Bool :=
  x.size == y.size && x.holes == y.holes && x.word == y.word

theorem matches_eq (x y : Key) : keyMatches x y = decide (x = y) := by
  cases x
  cases y
  apply Bool.eq_iff_iff.mpr
  simp only [keyMatches,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Key.mk.injEq]
  tauto

def eqRows (r s : Sparse ℕ) :=
  Radix.matchesRow 32 (Radix.quick 32 r) (Radix.quick 32 s)

def fastLoop (a : V) (d u : Slots.Record) : Bool :=
  has d.key.word [(a,a)] && keyMatches u.key (replaceFront d.key [(a,a)] [] 0) &&
    eqRows (scale (loopFactor d.key) u.row) d.row

def fastPair (z i : V) (s : Segment) (d u v : Slots.Record) : Bool :=
  let P := (z,i)::(i,z)::s.edges
  decide (i ≠ z) && detached d.key P z &&
    keyMatches u.key (replaceFront d.key P s.edges 0) &&
    keyMatches v.key (replaceFront d.key P (moved z i s.edges) 1) &&
    eqRows (pairedRow u.row v.row) d.row

def hot (T : Tape) (i w : ℕ) : Bool :=
  let p := left w
  let q := right w
  let d := directEntry T w
  let z := arg w 0
  let j := arg w 1
  if opcode w = 1 then
    prior i p && fastLoop z d (fastOut T p)
  else if opcode w = 4 then
    prior i p && prior i q && fastPair z j (contacts w z j) d (fastOut T p) (fastOut T q)
  else legal i w && verify 32 d (cachedRead T i w) (action w)

theorem hot_eq (T : Tape) (i w : ℕ) : hot T i w =
    (legal i w && verify 32 (directEntry T w) (cachedRead T i w) (action w)) := by
  by_cases h : opcode w = 1
  · have hh : legal i w = prior i (left w) := by unfold legal; rw [h]
    have ha : action w = .loop (arg w 0) (left w) := by unfold action; rw [h]
    rw [hh,ha]
    by_cases p : 0 < address (left w) ∧ address (left w) < i
    · simp only [hot,h,if_true,prior,p,true_and,verify,fastLoop,allowed,answer,
        matches_eq,eqRows,cachedRead,show (1:ℕ) ≠ 5 by decide,if_false]
    · simp [hot,h,prior,p]
  by_cases g : opcode w = 4
  · have hh : legal i w = (prior i (left w) && prior i (right w)) := by unfold legal; rw [g]
    have ha : action w = .pair (arg w 0) (arg w 1) (segment w (arg w 0) (arg w 1))
        (left w) (right w) := by unfold action; rw [g]
    rw [hh,ha]
    by_cases p : 0 < address (left w) ∧ address (left w) < i
    · by_cases q : 0 < address (right w) ∧ address (right w) < i
      · simp only [hot,g,show (4:ℕ) ≠ 1 by decide,if_true,if_false,prior,p,q,true_and,verify,fastPair,
          contacts_eq,allowed,answer,matches_eq,eqRows,cachedRead,show (4:ℕ) ≠ 5 by decide]
      · simp [hot,g,prior,q]
    · simp [hot,g,prior,p]
  · simp [hot,h,g]

def hotBatch (T : Tape) (first : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => hotBatch T first m && hot T (first+m+1) (T.nodes (first+m+1))

theorem verified_hot {T : Tape} {first count : ℕ} (h : hotBatch T first count = true) :
    Range T first count := by
  apply verified_cached
  suffices hotBatch T first count = cachedBatch T first count by exact this.symm.trans h
  clear h
  induction count with
  | zero => rfl
  | succ k ih => rw [hotBatch,ih,hot_eq,cachedBatch,cachedCheck]

end Sic4.Anchor.Replay.GraphTrace
