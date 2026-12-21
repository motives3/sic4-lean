import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point2_62 : Fin (Pivots.extra 2) := ⟨62,by decide +kernel⟩
private def summand2_62 := stripe lookup 2 point2_62

private def pieces2_62 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,9)
    ] : List (ℕ × ℕ)).map fun u => partSum summand2_62 u.1 u.2)

private def piece2_62 (j : ℕ) := pieces2_62.getD j 0

private theorem slice2_62_0 : partSum summand2_62 0 59 = piece2_62 0 := by
  decide +kernel

private theorem slice2_62_1 : partSum summand2_62 59 25 = piece2_62 1 := by
  decide +kernel

private theorem slice2_62_2 : partSum summand2_62 84 19 = piece2_62 2 := by
  decide +kernel

private theorem slice2_62_3 : partSum summand2_62 103 16 = piece2_62 3 := by
  decide +kernel

private theorem slice2_62_4 : partSum summand2_62 119 14 = piece2_62 4 := by
  decide +kernel

private theorem slice2_62_5 : partSum summand2_62 133 12 = piece2_62 5 := by
  decide +kernel

private theorem slice2_62_6 : partSum summand2_62 145 11 = piece2_62 6 := by
  decide +kernel

private theorem slice2_62_7 : partSum summand2_62 156 11 = piece2_62 7 := by
  decide +kernel

private theorem slice2_62_8 : partSum summand2_62 167 9 = piece2_62 8 := by
  decide +kernel

private theorem full2_62 : partSum summand2_62 0 176 =
    piece2_62 0 + piece2_62 1 + piece2_62 2 + piece2_62 3 + piece2_62 4 + piece2_62 5 + piece2_62 6 + piece2_62 7 + piece2_62 8 := by
  have t1 := append summand2_62 59 25 _ _ slice2_62_0 slice2_62_1
  have t2 := append summand2_62 84 19 _ _ t1 slice2_62_2
  have t3 := append summand2_62 103 16 _ _ t2 slice2_62_3
  have t4 := append summand2_62 119 14 _ _ t3 slice2_62_4
  have t5 := append summand2_62 133 12 _ _ t4 slice2_62_5
  have t6 := append summand2_62 145 11 _ _ t5 slice2_62_6
  have t7 := append summand2_62 156 11 _ _ t6 slice2_62_7
  have t8 := append summand2_62 167 9 _ _ t7 slice2_62_8
  exact t8

theorem column2_62 : checked lookup 2 ⟨62,by decide +kernel⟩ :=
  checked_from_parts lookup 2 point2_62 _ full2_62 (by decide +kernel)

end Sic4.Anchor.Measure
