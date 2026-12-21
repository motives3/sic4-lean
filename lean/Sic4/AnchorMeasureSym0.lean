import Sic4.AnchorMeasureFormula
import Sic4.AnchorSegments

/-! Equality of the two triangular selector arrays, including zero rows. -/
namespace Sic4.Anchor.Measure
open Data Columns

set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

private def sym0 (r : Fin 242) : Prop :=
  ∀ s : Fin 242, request 0 r s = request 0 s r

private instance (i) : Decidable (sym0 i) := by unfold sym0; infer_instance

private theorem block0_0 : part sym0 0 := by decide +kernel
private theorem block0_1 : part sym0 1 := by decide +kernel
private theorem block0_2 : part sym0 2 := by decide +kernel
private theorem block0_3 : part sym0 3 := by decide +kernel
private theorem block0_4 : part sym0 4 := by decide +kernel
private theorem block0_5 : part sym0 5 := by decide +kernel
private theorem block0_6 : part sym0 6 := by decide +kernel
private theorem block0_7 : part sym0 7 := by decide +kernel
private theorem block0_8 : part sym0 8 := by decide +kernel
private theorem block0_9 : part sym0 9 := by decide +kernel
private theorem block0_10 : part sym0 10 := by decide +kernel
private theorem block0_11 : part sym0 11 := by decide +kernel
private theorem block0_12 : part sym0 12 := by decide +kernel
private theorem block0_13 : part sym0 13 := by decide +kernel
private theorem block0_14 : part sym0 14 := by decide +kernel
private theorem block0_15 : part sym0 15 := by decide +kernel
private theorem block0_16 : part sym0 16 := by decide +kernel
private theorem block0_17 : part sym0 17 := by decide +kernel
private theorem block0_18 : part sym0 18 := by decide +kernel
private theorem block0_19 : part sym0 19 := by decide +kernel
private theorem block0_20 : part sym0 20 := by decide +kernel
private theorem block0_21 : part sym0 21 := by decide +kernel
private theorem block0_22 : part sym0 22 := by decide +kernel
private theorem block0_23 : part sym0 23 := by decide +kernel
private theorem block0_24 : part sym0 24 := by decide +kernel
private theorem block0_25 : part sym0 25 := by decide +kernel
private theorem block0_26 : part sym0 26 := by decide +kernel
private theorem block0_27 : part sym0 27 := by decide +kernel
private theorem block0_28 : part sym0 28 := by decide +kernel
private theorem block0_29 : part sym0 29 := by decide +kernel
private theorem block0_30 : part sym0 30 := by decide +kernel

theorem sorted0 (r s : Fin (size 0)) : request 0 r s = request 0 s r := by
  refine all_parts sym0 ?_ r s
  intro j
  fin_cases j
  · exact block0_0
  · exact block0_1
  · exact block0_2
  · exact block0_3
  · exact block0_4
  · exact block0_5
  · exact block0_6
  · exact block0_7
  · exact block0_8
  · exact block0_9
  · exact block0_10
  · exact block0_11
  · exact block0_12
  · exact block0_13
  · exact block0_14
  · exact block0_15
  · exact block0_16
  · exact block0_17
  · exact block0_18
  · exact block0_19
  · exact block0_20
  · exact block0_21
  · exact block0_22
  · exact block0_23
  · exact block0_24
  · exact block0_25
  · exact block0_26
  · exact block0_27
  · exact block0_28
  · exact block0_29
  · exact block0_30

end Sic4.Anchor.Measure
