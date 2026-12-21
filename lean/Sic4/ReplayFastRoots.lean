import Sic4.ReplayFiveFirst
import Sic4.ReplayPatterns
import Sic4.ReplayGraphKeys
import Sic4.ReplayLinearSpan
import Sic4.ReplayMinorSecond

/-! Indexed readers for both sorts of root. The key cache only
affects how labels are evaluated, not which equalities are tested. -/
namespace Sic4.Anchor.Replay.Roots
open Graph Slots Elim Queries GraphTrace
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def fast (r : ℕ) : Slots.Record :=
  if 0 < address r ∧ address r ≤ 1090840 then fastOut GraphTrace.fixed r else empty

theorem fast_eq : fast = get GraphTrace.fixed := by
  funext r
  simp only [fast,get,fastOut_eq]

def quickMarks (q : Q) : Prop :=
  (fast (ptr q 0)).key = target finSumFinEquiv (fits q 3 (by decide)) (canonical q.val) ∧
  (fast (ptr q 1)).key = target finSumFinEquiv (fits q 2 (by decide))
    (mergeAnchors collapse01 (canonical q.val)) ∧
  (fast (ptr q 2)).key = target finSumFinEquiv (fits q 2 (by decide))
    (mergeAnchors collapse02 (canonical q.val)) ∧
  (fast (ptr q 3)).key = target finSumFinEquiv (fits q 2 (by decide))
    (mergeAnchors collapse12 (canonical q.val)) ∧
  (fast (ptr q 4)).key = target finSumFinEquiv (fits q 1 (by decide))
    (mergeAnchors collapseAll (canonical q.val))

instance (q) : Decidable (quickMarks q) := by unfold quickMarks; infer_instance

def quickQuery (j : ℕ) : Prop :=
  if h : j < 11792 then quickMarks ⟨j,h⟩ ∧ answer GraphTrace.fixed ⟨j,h⟩ else True

instance (j) : Decidable (quickQuery j) := by unfold quickQuery; infer_instance

theorem quickQuery_eq (j) : quickQuery j = testQuery j := by
  simp only [quickQuery,testQuery,five,quickMarks,marks,fast_eq]

def checkQuery (j : ℕ) := decide (quickQuery j)
def checkMinor (i : ℕ) := decide (Patterns.test fast i)

theorem allQuery (r : Linear.Holds checkQuery 32 11792) (q : Q) : five GraphTrace.fixed q := by
  have t : testQuery q.val := by
    rcases lt_or_ge q.val 32 with lt|le
    · exact firstQueries ⟨q.val,lt⟩
    rw [← quickQuery_eq]
    exact of_decide_eq_true (r _ le q.isLt)
  simpa only [testQuery,dif_pos q.isLt] using t

theorem allMinor (h : Ready GraphTrace.fixed 1090840) (r : Linear.Holds checkMinor 2 8194)
    (S : SIC) (i : Fin 8194) :
    value (moments GraphTrace.fixed.dict S) (Linear.start i.val) = 0 := by
  rcases i with ⟨i,hi⟩
  rcases i with _|i
  · exact start_sound GraphTrace.fixed h 0 initial S
  rcases i with _|i
  · exact start_sound GraphTrace.fixed h 1 second S
  · have t : Patterns.test fast (i+2) := of_decide_eq_true (r _ (by omega) hi)
    rw [fast_eq] at t
    exact Patterns.sound h _ t S

end Sic4.Anchor.Replay.Roots
