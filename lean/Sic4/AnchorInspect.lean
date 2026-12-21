import Sic4.AnchorPivotResidual
import Sic4.AnchorPivotFamily

/-! The two pivot comparisons use a single packed product. -/
namespace Sic4.Anchor.Pivots
open Columns Correction
set_option exponentiation.threshold 800
set_option maxHeartbeats 1500000

def first (b : Fin 12) (A : Table b) (i : Fin (Data.size b)) : Column :=
  product (payload b).X (numerator b A) i

def inspect (b : Fin 12) (A : Table b) : Prop :=
  leftTest (checked b).pivot (first b A) ≤ 2^444 ∧
  rightTest (rank b) (Y b) (first b A) ≤ 2^474

instance (b : Fin 12) (A : Table b) : Decidable (inspect b A) := by
  unfold inspect
  infer_instance

theorem sufficient (b : Fin 12) (A : Table b) (test : inspect b A) : Defect b A ∧ Null b A :=
  ⟨defect_of_test _ _ _ (first b A) (fun _ => rfl) test.1,
    null_of_test _ _ _ (first b A) (fun _ => rfl) test.2⟩

end Sic4.Anchor.Pivots
