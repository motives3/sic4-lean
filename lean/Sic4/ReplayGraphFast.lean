import Sic4.ReplayGraphRange

/-! Arithmetic decoding of the graph keys. The integer recurrence reads
one six-bit arc at a time, keeping the lookup independent of list order. -/
namespace Sic4.Anchor.Replay.GraphTrace
open Elim Slots

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

private def point (w : ℕ) : Pair :=
  (Fin.ofNat 7 (w % 8), Fin.ofNat 7 ((w >>> 3) % 8))

private theorem next (k w : ℕ) :
    arcs 7 w (k+1) = point w :: arcs 7 (w >>> 6) k := by
  rw [arcs,List.ofFn_succ]
  congr 1
  · unfold arcs
    refine congrArg List.ofFn ?_
    funext j
    rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm (6*j.val) 6, Nat.add_assoc,
      Nat.shiftRight_add,Nat.shiftRight_add]

def marksOf (i j : ℕ) : ℕ :=
  (1 <<< (7*i)) + (1 <<< (7*j)) + (1 <<< (7*(7 + 7*i+j)))

def scan (f : Equiv.Perm V) (r : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w =>
    let i := (f (Fin.ofNat 7 (w % 8))).val
    let j := (f (Fin.ofNat 7 ((w >>> 3) % 8))).val
    (if r then marksOf j i else marksOf i j) + scan f r k (w >>> 6)

theorem scan_eq (f : Equiv.Perm V) (r : Bool) (k w : ℕ) :
    scan f r k w = code (act f r (arcs 7 w k)) := by
  induction k generalizing w with
  | zero => cases r <;> rfl
  | succ k ih =>
    rw [scan,ih,next]
    cases r <;> simp only [act,List.map_cons,code_cons,Bool.false_eq_true,if_false,if_true]
    all_goals rfl

def rawKey (w : ℕ) : Key :=
  ⟨scan (Equiv.refl _) false (lengthOf w) w,lengthOf w,holes w⟩

def restoreKey (ptr w : ℕ) : Key :=
  if ptr >>> 21 = 0 then rawKey w else
    ⟨scan (movement 7 (ordinal ptr)).symm (reversed ptr) (lengthOf w) w,lengthOf w,holes w⟩

theorem rawKey_eq (w : ℕ) : rawKey w = key (edges w) (holes w) := by
  simp [rawKey,scan_eq,act,key,edges,arcs]

theorem restoreKey_eq (ptr w : ℕ) :
    restoreKey ptr w = key (restore ptr (edges w)) (holes w) := by
  unfold restoreKey restore
  split
  · exact rawKey_eq _
  · rw [scan_eq]
    cases h : reversed ptr <;> simp [key,edges,arcs,act]

def fastRead (T : Tape) (i w ptr : ℕ) : Slots.Record :=
  if opcode w = 5 then seed T ptr (arg w 0).val
  else if 0 < address ptr ∧ address ptr < i then
    let v := T.nodes (address ptr)
    ⟨restoreKey ptr v,row T v⟩
  else empty

theorem fastRead_eq (T : Tape) (i w : ℕ) : fastRead T i w = read T i w := by
  funext ptr
  simp only [fastRead,read,output,restoreKey_eq]

def fastCheck (T : Tape) (i : ℕ) : Bool :=
  let w := T.nodes i
  legal i w && verify 32 ⟨rawKey w, row T w⟩ (fastRead T i w) (action w)

theorem fastCheck_eq (T : Tape) : fastCheck T = check T := by
  funext i
  simp only [fastCheck,check,entry,rawKey_eq,fastRead_eq]

def fastBatch (T : Tape) (first : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => fastBatch T first m && fastCheck T (first+m+1)

theorem verified_fast {T : Tape} {first count : ℕ} (h : fastBatch T first count = true) :
    Range T first count := by
  apply verified
  suffices fastBatch T first count = batch T first count by exact this.symm.trans h
  clear h
  induction count with
  | zero => rfl
  | succ k ih => rw [fastBatch,ih,fastCheck_eq,batch]

end Sic4.Anchor.Replay.GraphTrace
