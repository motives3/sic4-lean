import Sic4.AnchorMeasureFormula
import Sic4.AnchorSegments

/-! Equality of the two triangular selector arrays, including zero rows. -/
namespace Sic4.Anchor.Measure
open Data Columns

set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

private def sym2 (r : Fin 176) : Prop :=
  ∀ s : Fin 176, request 2 r s = request 2 s r

private instance (i) : Decidable (sym2 i) := by unfold sym2; infer_instance

private theorem block2_0 : part sym2 0 := by decide +kernel
private theorem block2_1 : part sym2 1 := by decide +kernel
private theorem block2_2 : part sym2 2 := by decide +kernel
private theorem block2_3 : part sym2 3 := by decide +kernel
private theorem block2_4 : part sym2 4 := by decide +kernel
private theorem block2_5 : part sym2 5 := by decide +kernel
private theorem block2_6 : part sym2 6 := by decide +kernel
private theorem block2_7 : part sym2 7 := by decide +kernel
private theorem block2_8 : part sym2 8 := by decide +kernel
private theorem block2_9 : part sym2 9 := by decide +kernel
private theorem block2_10 : part sym2 10 := by decide +kernel
private theorem block2_11 : part sym2 11 := by decide +kernel
private theorem block2_12 : part sym2 12 := by decide +kernel
private theorem block2_13 : part sym2 13 := by decide +kernel
private theorem block2_14 : part sym2 14 := by decide +kernel
private theorem block2_15 : part sym2 15 := by decide +kernel
private theorem block2_16 : part sym2 16 := by decide +kernel
private theorem block2_17 : part sym2 17 := by decide +kernel
private theorem block2_18 : part sym2 18 := by decide +kernel
private theorem block2_19 : part sym2 19 := by decide +kernel
private theorem block2_20 : part sym2 20 := by decide +kernel
private theorem block2_21 : part sym2 21 := by decide +kernel

theorem sorted2 (r s : Fin (size 2)) : request 2 r s = request 2 s r := by
  refine all_parts sym2 ?_ r s
  intro j
  fin_cases j
  · exact block2_0
  · exact block2_1
  · exact block2_2
  · exact block2_3
  · exact block2_4
  · exact block2_5
  · exact block2_6
  · exact block2_7
  · exact block2_8
  · exact block2_9
  · exact block2_10
  · exact block2_11
  · exact block2_12
  · exact block2_13
  · exact block2_14
  · exact block2_15
  · exact block2_16
  · exact block2_17
  · exact block2_18
  · exact block2_19
  · exact block2_20
  · exact block2_21

private def sym3 (r : Fin 156) : Prop :=
  ∀ s : Fin 156, request 3 r s = request 3 s r

private instance (i) : Decidable (sym3 i) := by unfold sym3; infer_instance

private theorem block3_0 : part sym3 0 := by decide +kernel
private theorem block3_1 : part sym3 1 := by decide +kernel
private theorem block3_2 : part sym3 2 := by decide +kernel
private theorem block3_3 : part sym3 3 := by decide +kernel
private theorem block3_4 : part sym3 4 := by decide +kernel
private theorem block3_5 : part sym3 5 := by decide +kernel
private theorem block3_6 : part sym3 6 := by decide +kernel
private theorem block3_7 : part sym3 7 := by decide +kernel
private theorem block3_8 : part sym3 8 := by decide +kernel
private theorem block3_9 : part sym3 9 := by decide +kernel
private theorem block3_10 : part sym3 10 := by decide +kernel
private theorem block3_11 : part sym3 11 := by decide +kernel
private theorem block3_12 : part sym3 12 := by decide +kernel
private theorem block3_13 : part sym3 13 := by decide +kernel
private theorem block3_14 : part sym3 14 := by decide +kernel
private theorem block3_15 : part sym3 15 := by decide +kernel
private theorem block3_16 : part sym3 16 := by decide +kernel
private theorem block3_17 : part sym3 17 := by decide +kernel
private theorem block3_18 : part sym3 18 := by decide +kernel
private theorem block3_19 : part sym3 19 := by decide +kernel

theorem sorted3 (r s : Fin (size 3)) : request 3 r s = request 3 s r := by
  refine all_parts sym3 ?_ r s
  intro j
  fin_cases j
  · exact block3_0
  · exact block3_1
  · exact block3_2
  · exact block3_3
  · exact block3_4
  · exact block3_5
  · exact block3_6
  · exact block3_7
  · exact block3_8
  · exact block3_9
  · exact block3_10
  · exact block3_11
  · exact block3_12
  · exact block3_13
  · exact block3_14
  · exact block3_15
  · exact block3_16
  · exact block3_17
  · exact block3_18
  · exact block3_19

end Sic4.Anchor.Measure
