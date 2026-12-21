import Sic4.AnchorMeasureFormula
import Sic4.AnchorSegments

/-! Equality of the two triangular selector arrays, including zero rows. -/
namespace Sic4.Anchor.Measure
open Data Columns

set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

private def sym4 (r : Fin 121) : Prop :=
  ∀ s : Fin 121, request 4 r s = request 4 s r

private instance (i) : Decidable (sym4 i) := by unfold sym4; infer_instance

private theorem block4_0 : part sym4 0 := by decide +kernel
private theorem block4_1 : part sym4 1 := by decide +kernel
private theorem block4_2 : part sym4 2 := by decide +kernel
private theorem block4_3 : part sym4 3 := by decide +kernel
private theorem block4_4 : part sym4 4 := by decide +kernel
private theorem block4_5 : part sym4 5 := by decide +kernel
private theorem block4_6 : part sym4 6 := by decide +kernel
private theorem block4_7 : part sym4 7 := by decide +kernel
private theorem block4_8 : part sym4 8 := by decide +kernel
private theorem block4_9 : part sym4 9 := by decide +kernel
private theorem block4_10 : part sym4 10 := by decide +kernel
private theorem block4_11 : part sym4 11 := by decide +kernel
private theorem block4_12 : part sym4 12 := by decide +kernel
private theorem block4_13 : part sym4 13 := by decide +kernel
private theorem block4_14 : part sym4 14 := by decide +kernel
private theorem block4_15 : part sym4 15 := by decide +kernel

theorem sorted4 (r s : Fin (size 4)) : request 4 r s = request 4 s r := by
  refine all_parts sym4 ?_ r s
  intro j
  fin_cases j
  · exact block4_0
  · exact block4_1
  · exact block4_2
  · exact block4_3
  · exact block4_4
  · exact block4_5
  · exact block4_6
  · exact block4_7
  · exact block4_8
  · exact block4_9
  · exact block4_10
  · exact block4_11
  · exact block4_12
  · exact block4_13
  · exact block4_14
  · exact block4_15

private def sym5 (r : Fin 84) : Prop :=
  ∀ s : Fin 84, request 5 r s = request 5 s r

private instance (i) : Decidable (sym5 i) := by unfold sym5; infer_instance

private theorem block5_0 : part sym5 0 := by decide +kernel
private theorem block5_1 : part sym5 1 := by decide +kernel
private theorem block5_2 : part sym5 2 := by decide +kernel
private theorem block5_3 : part sym5 3 := by decide +kernel
private theorem block5_4 : part sym5 4 := by decide +kernel
private theorem block5_5 : part sym5 5 := by decide +kernel
private theorem block5_6 : part sym5 6 := by decide +kernel
private theorem block5_7 : part sym5 7 := by decide +kernel
private theorem block5_8 : part sym5 8 := by decide +kernel
private theorem block5_9 : part sym5 9 := by decide +kernel
private theorem block5_10 : part sym5 10 := by decide +kernel

theorem sorted5 (r s : Fin (size 5)) : request 5 r s = request 5 s r := by
  refine all_parts sym5 ?_ r s
  intro j
  fin_cases j
  · exact block5_0
  · exact block5_1
  · exact block5_2
  · exact block5_3
  · exact block5_4
  · exact block5_5
  · exact block5_6
  · exact block5_7
  · exact block5_8
  · exact block5_9
  · exact block5_10

private def sym6 (r : Fin 99) : Prop :=
  ∀ s : Fin 99, request 6 r s = request 6 s r

private instance (i) : Decidable (sym6 i) := by unfold sym6; infer_instance

private theorem block6_0 : part sym6 0 := by decide +kernel
private theorem block6_1 : part sym6 1 := by decide +kernel
private theorem block6_2 : part sym6 2 := by decide +kernel
private theorem block6_3 : part sym6 3 := by decide +kernel
private theorem block6_4 : part sym6 4 := by decide +kernel
private theorem block6_5 : part sym6 5 := by decide +kernel
private theorem block6_6 : part sym6 6 := by decide +kernel
private theorem block6_7 : part sym6 7 := by decide +kernel
private theorem block6_8 : part sym6 8 := by decide +kernel
private theorem block6_9 : part sym6 9 := by decide +kernel
private theorem block6_10 : part sym6 10 := by decide +kernel
private theorem block6_11 : part sym6 11 := by decide +kernel
private theorem block6_12 : part sym6 12 := by decide +kernel

theorem sorted6 (r s : Fin (size 6)) : request 6 r s = request 6 s r := by
  refine all_parts sym6 ?_ r s
  intro j
  fin_cases j
  · exact block6_0
  · exact block6_1
  · exact block6_2
  · exact block6_3
  · exact block6_4
  · exact block6_5
  · exact block6_6
  · exact block6_7
  · exact block6_8
  · exact block6_9
  · exact block6_10
  · exact block6_11
  · exact block6_12

private def sym7 (r : Fin 79) : Prop :=
  ∀ s : Fin 79, request 7 r s = request 7 s r

private instance (i) : Decidable (sym7 i) := by unfold sym7; infer_instance

private theorem block7_0 : part sym7 0 := by decide +kernel
private theorem block7_1 : part sym7 1 := by decide +kernel
private theorem block7_2 : part sym7 2 := by decide +kernel
private theorem block7_3 : part sym7 3 := by decide +kernel
private theorem block7_4 : part sym7 4 := by decide +kernel
private theorem block7_5 : part sym7 5 := by decide +kernel
private theorem block7_6 : part sym7 6 := by decide +kernel
private theorem block7_7 : part sym7 7 := by decide +kernel
private theorem block7_8 : part sym7 8 := by decide +kernel
private theorem block7_9 : part sym7 9 := by decide +kernel

theorem sorted7 (r s : Fin (size 7)) : request 7 r s = request 7 s r := by
  refine all_parts sym7 ?_ r s
  intro j
  fin_cases j
  · exact block7_0
  · exact block7_1
  · exact block7_2
  · exact block7_3
  · exact block7_4
  · exact block7_5
  · exact block7_6
  · exact block7_7
  · exact block7_8
  · exact block7_9

private def sym8 (r : Fin 58) : Prop :=
  ∀ s : Fin 58, request 8 r s = request 8 s r

private instance (i) : Decidable (sym8 i) := by unfold sym8; infer_instance

private theorem block8_0 : part sym8 0 := by decide +kernel
private theorem block8_1 : part sym8 1 := by decide +kernel
private theorem block8_2 : part sym8 2 := by decide +kernel
private theorem block8_3 : part sym8 3 := by decide +kernel
private theorem block8_4 : part sym8 4 := by decide +kernel
private theorem block8_5 : part sym8 5 := by decide +kernel
private theorem block8_6 : part sym8 6 := by decide +kernel
private theorem block8_7 : part sym8 7 := by decide +kernel

theorem sorted8 (r s : Fin (size 8)) : request 8 r s = request 8 s r := by
  refine all_parts sym8 ?_ r s
  intro j
  fin_cases j
  · exact block8_0
  · exact block8_1
  · exact block8_2
  · exact block8_3
  · exact block8_4
  · exact block8_5
  · exact block8_6
  · exact block8_7

private def sym9 (r : Fin 68) : Prop :=
  ∀ s : Fin 68, request 9 r s = request 9 s r

private instance (i) : Decidable (sym9 i) := by unfold sym9; infer_instance

private theorem block9_0 : part sym9 0 := by decide +kernel
private theorem block9_1 : part sym9 1 := by decide +kernel
private theorem block9_2 : part sym9 2 := by decide +kernel
private theorem block9_3 : part sym9 3 := by decide +kernel
private theorem block9_4 : part sym9 4 := by decide +kernel
private theorem block9_5 : part sym9 5 := by decide +kernel
private theorem block9_6 : part sym9 6 := by decide +kernel
private theorem block9_7 : part sym9 7 := by decide +kernel
private theorem block9_8 : part sym9 8 := by decide +kernel

theorem sorted9 (r s : Fin (size 9)) : request 9 r s = request 9 s r := by
  refine all_parts sym9 ?_ r s
  intro j
  fin_cases j
  · exact block9_0
  · exact block9_1
  · exact block9_2
  · exact block9_3
  · exact block9_4
  · exact block9_5
  · exact block9_6
  · exact block9_7
  · exact block9_8

private def sym10 (r : Fin 51) : Prop :=
  ∀ s : Fin 51, request 10 r s = request 10 s r

private instance (i) : Decidable (sym10 i) := by unfold sym10; infer_instance

private theorem block10_0 : part sym10 0 := by decide +kernel
private theorem block10_1 : part sym10 1 := by decide +kernel
private theorem block10_2 : part sym10 2 := by decide +kernel
private theorem block10_3 : part sym10 3 := by decide +kernel
private theorem block10_4 : part sym10 4 := by decide +kernel
private theorem block10_5 : part sym10 5 := by decide +kernel
private theorem block10_6 : part sym10 6 := by decide +kernel

theorem sorted10 (r s : Fin (size 10)) : request 10 r s = request 10 s r := by
  refine all_parts sym10 ?_ r s
  intro j
  fin_cases j
  · exact block10_0
  · exact block10_1
  · exact block10_2
  · exact block10_3
  · exact block10_4
  · exact block10_5
  · exact block10_6

private def sym11 (r : Fin 44) : Prop :=
  ∀ s : Fin 44, request 11 r s = request 11 s r

private instance (i) : Decidable (sym11 i) := by unfold sym11; infer_instance

private theorem block11_0 : part sym11 0 := by decide +kernel
private theorem block11_1 : part sym11 1 := by decide +kernel
private theorem block11_2 : part sym11 2 := by decide +kernel
private theorem block11_3 : part sym11 3 := by decide +kernel
private theorem block11_4 : part sym11 4 := by decide +kernel
private theorem block11_5 : part sym11 5 := by decide +kernel

theorem sorted11 (r s : Fin (size 11)) : request 11 r s = request 11 s r := by
  refine all_parts sym11 ?_ r s
  intro j
  fin_cases j
  · exact block11_0
  · exact block11_1
  · exact block11_2
  · exact block11_3
  · exact block11_4
  · exact block11_5

end Sic4.Anchor.Measure
