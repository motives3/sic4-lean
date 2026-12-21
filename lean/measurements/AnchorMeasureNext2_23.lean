import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point2_23 : Fin (Pivots.extra 2) := ⟨23,by decide +kernel⟩
private def summand2_23 := stripe lookup 2 point2_23

private def pieces2_23 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,9)
    ] : List (ℕ × ℕ)).map fun u => partSum summand2_23 u.1 u.2)

private def piece2_23 (j : ℕ) := pieces2_23.getD j 0

private theorem slice2_23_0 : partSum summand2_23 0 59 = piece2_23 0 := by
  decide +kernel

private theorem slice2_23_1 : partSum summand2_23 59 25 = piece2_23 1 := by
  decide +kernel

private theorem slice2_23_2 : partSum summand2_23 84 19 = piece2_23 2 := by
  decide +kernel

private theorem slice2_23_3 : partSum summand2_23 103 16 = piece2_23 3 := by
  decide +kernel

private theorem slice2_23_4 : partSum summand2_23 119 14 = piece2_23 4 := by
  decide +kernel

private theorem slice2_23_5 : partSum summand2_23 133 12 = piece2_23 5 := by
  decide +kernel

private theorem slice2_23_6 : partSum summand2_23 145 11 = piece2_23 6 := by
  decide +kernel

private theorem slice2_23_7 : partSum summand2_23 156 11 = piece2_23 7 := by
  decide +kernel

private theorem slice2_23_8 : partSum summand2_23 167 9 = piece2_23 8 := by
  decide +kernel

private theorem full2_23 : partSum summand2_23 0 176 =
    piece2_23 0 + piece2_23 1 + piece2_23 2 + piece2_23 3 + piece2_23 4 + piece2_23 5 + piece2_23 6 + piece2_23 7 + piece2_23 8 := by
  have t1 := append summand2_23 59 25 _ _ slice2_23_0 slice2_23_1
  have t2 := append summand2_23 84 19 _ _ t1 slice2_23_2
  have t3 := append summand2_23 103 16 _ _ t2 slice2_23_3
  have t4 := append summand2_23 119 14 _ _ t3 slice2_23_4
  have t5 := append summand2_23 133 12 _ _ t4 slice2_23_5
  have t6 := append summand2_23 145 11 _ _ t5 slice2_23_6
  have t7 := append summand2_23 156 11 _ _ t6 slice2_23_7
  have t8 := append summand2_23 167 9 _ _ t7 slice2_23_8
  exact t8

theorem column2_23 : checked lookup 2 ⟨23,by decide +kernel⟩ :=
  checked_from_parts lookup 2 point2_23 _ full2_23 (by decide +kernel)

end Sic4.Anchor.Measure
