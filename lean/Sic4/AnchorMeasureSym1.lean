import Sic4.AnchorMeasureFormula
import Sic4.AnchorSegments

/-! Equality of the two triangular selector arrays, including zero rows. -/
namespace Sic4.Anchor.Measure
open Data Columns

set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

private def sym1 (r : Fin 222) : Prop :=
  ∀ s : Fin 222, request 1 r s = request 1 s r

private instance (i) : Decidable (sym1 i) := by unfold sym1; infer_instance

private theorem block1_0 : part sym1 0 := by decide +kernel
private theorem block1_1 : part sym1 1 := by decide +kernel
private theorem block1_2 : part sym1 2 := by decide +kernel
private theorem block1_3 : part sym1 3 := by decide +kernel
private theorem block1_4 : part sym1 4 := by decide +kernel
private theorem block1_5 : part sym1 5 := by decide +kernel
private theorem block1_6 : part sym1 6 := by decide +kernel
private theorem block1_7 : part sym1 7 := by decide +kernel
private theorem block1_8 : part sym1 8 := by decide +kernel
private theorem block1_9 : part sym1 9 := by decide +kernel
private theorem block1_10 : part sym1 10 := by decide +kernel
private theorem block1_11 : part sym1 11 := by decide +kernel
private theorem block1_12 : part sym1 12 := by decide +kernel
private theorem block1_13 : part sym1 13 := by decide +kernel
private theorem block1_14 : part sym1 14 := by decide +kernel
private theorem block1_15 : part sym1 15 := by decide +kernel
private theorem block1_16 : part sym1 16 := by decide +kernel
private theorem block1_17 : part sym1 17 := by decide +kernel
private theorem block1_18 : part sym1 18 := by decide +kernel
private theorem block1_19 : part sym1 19 := by decide +kernel
private theorem block1_20 : part sym1 20 := by decide +kernel
private theorem block1_21 : part sym1 21 := by decide +kernel
private theorem block1_22 : part sym1 22 := by decide +kernel
private theorem block1_23 : part sym1 23 := by decide +kernel
private theorem block1_24 : part sym1 24 := by decide +kernel
private theorem block1_25 : part sym1 25 := by decide +kernel
private theorem block1_26 : part sym1 26 := by decide +kernel
private theorem block1_27 : part sym1 27 := by decide +kernel

theorem sorted1 (r s : Fin (size 1)) : request 1 r s = request 1 s r := by
  refine all_parts sym1 ?_ r s
  intro j
  fin_cases j
  · exact block1_0
  · exact block1_1
  · exact block1_2
  · exact block1_3
  · exact block1_4
  · exact block1_5
  · exact block1_6
  · exact block1_7
  · exact block1_8
  · exact block1_9
  · exact block1_10
  · exact block1_11
  · exact block1_12
  · exact block1_13
  · exact block1_14
  · exact block1_15
  · exact block1_16
  · exact block1_17
  · exact block1_18
  · exact block1_19
  · exact block1_20
  · exact block1_21
  · exact block1_22
  · exact block1_23
  · exact block1_24
  · exact block1_25
  · exact block1_26
  · exact block1_27

end Sic4.Anchor.Measure
