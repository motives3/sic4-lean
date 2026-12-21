import Sic4.ReplayRootRead
import Sic4.ReplayQueryData
import Sic4.ReplayQueryLinks
import Sic4.ReplayLinearRows
import Sic4.AnchorQueryRows

/-! The roots of each five-term expansion include the loops formed by
identifying marked vertices. Their numerical factors are already part
of the graph program, so each output row is used at its original scale. -/
namespace Sic4.Anchor.Replay.Roots
open Graph Slots Elim Queries
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

abbrev Q := Fin 11792
def ptr (q : Q) (j : ℕ) := Records.queryLink (5*q.val+j)

theorem fits (q : Q) (n : ℕ) (h : n ≤ 3) : n + aux q.val ≤ 7 :=
  (Nat.add_le_add_right h _).trans (canonical_size q)

def rad (q : Q) := (Data.decode (Data.rowNumber q.val)).rad

variable (T : GraphTrace.Tape)

def marks (q : Q) : Prop :=
  (get T (ptr q 0)).key = target finSumFinEquiv (fits q 3 (by decide)) (canonical q.val) ∧
  (get T (ptr q 1)).key = target finSumFinEquiv (fits q 2 (by decide))
    (mergeAnchors collapse01 (canonical q.val)) ∧
  (get T (ptr q 2)).key = target finSumFinEquiv (fits q 2 (by decide))
    (mergeAnchors collapse02 (canonical q.val)) ∧
  (get T (ptr q 3)).key = target finSumFinEquiv (fits q 2 (by decide))
    (mergeAnchors collapse12 (canonical q.val)) ∧
  (get T (ptr q 4)).key = target finSumFinEquiv (fits q 1 (by decide))
    (mergeAnchors collapseAll (canonical q.val))

instance (q) : Decidable (marks T q) := by unfold marks; infer_instance

def answer (q : Q) : Prop :=
  same (combineFive (get T (ptr q 0)).row (get T (ptr q 1)).row (get T (ptr q 2)).row
      (get T (ptr q 3)).row (get T (ptr q 4)).row) (Linear.raw q.val) = true ∧
    rad q = radicand (canonical q.val)

instance (q) : Decidable (answer T q) := by unfold answer; infer_instance

def five (q : Q) := marks T q ∧ answer T q

instance (q) : Decidable (five T q) := by unfold five; infer_instance

def query (q : Q) (p : five T q) :
    Slots.Query (get T) (canonical q.val) (Linear.raw q.val) (rad q) where
  unrestricted := ⟨ptr q 0,_,finSumFinEquiv,fits q 3 (by decide),p.1.1⟩
  first := ⟨ptr q 1,_,finSumFinEquiv,fits q 2 (by decide),p.1.2.1⟩
  second := ⟨ptr q 2,_,finSumFinEquiv,fits q 2 (by decide),p.1.2.2.1⟩
  third := ⟨ptr q 3,_,finSumFinEquiv,fits q 2 (by decide),p.1.2.2.2.1⟩
  all := ⟨ptr q 4,_,finSumFinEquiv,fits q 1 (by decide),p.1.2.2.2.2⟩
  check := p.2.1
  parity := p.2.2

theorem five_sound (h : GraphTrace.Ready T 1090840) (q : Q) (p : five T q) (S : SIC) :
    Real.sqrt 5 ^ ((canonical q.val).length % 2) * deltaDistinct S (canonical q.val) =
      Real.sqrt (rad q) * value (moments T.dict S) (Linear.raw q.val) :=
  (query T q p).sound (get_good h S) (canonical_len q) (canonical_bal q)

end Sic4.Anchor.Replay.Roots
