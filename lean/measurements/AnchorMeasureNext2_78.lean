import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point2_78 : Fin (Pivots.extra 2) := ⟨78,by decide +kernel⟩
private def summand2_78 := stripe lookup 2 point2_78

private def pieces2_78 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,9)
    ] : List (ℕ × ℕ)).map fun u => partSum summand2_78 u.1 u.2)

private def piece2_78 (j : ℕ) := pieces2_78.getD j 0

private theorem slice2_78_0 : partSum summand2_78 0 59 = piece2_78 0 := by
  decide +kernel

private theorem slice2_78_1 : partSum summand2_78 59 25 = piece2_78 1 := by
  decide +kernel

private theorem slice2_78_2 : partSum summand2_78 84 19 = piece2_78 2 := by
  decide +kernel

private theorem slice2_78_3 : partSum summand2_78 103 16 = piece2_78 3 := by
  decide +kernel

private theorem slice2_78_4 : partSum summand2_78 119 14 = piece2_78 4 := by
  decide +kernel

private theorem slice2_78_5 : partSum summand2_78 133 12 = piece2_78 5 := by
  decide +kernel

private theorem slice2_78_6 : partSum summand2_78 145 11 = piece2_78 6 := by
  decide +kernel

private theorem slice2_78_7 : partSum summand2_78 156 11 = piece2_78 7 := by
  decide +kernel

private theorem slice2_78_8 : partSum summand2_78 167 9 = piece2_78 8 := by
  decide +kernel

private theorem full2_78 : partSum summand2_78 0 176 =
    piece2_78 0 + piece2_78 1 + piece2_78 2 + piece2_78 3 + piece2_78 4 + piece2_78 5 + piece2_78 6 + piece2_78 7 + piece2_78 8 := by
  have t1 := append summand2_78 59 25 _ _ slice2_78_0 slice2_78_1
  have t2 := append summand2_78 84 19 _ _ t1 slice2_78_2
  have t3 := append summand2_78 103 16 _ _ t2 slice2_78_3
  have t4 := append summand2_78 119 14 _ _ t3 slice2_78_4
  have t5 := append summand2_78 133 12 _ _ t4 slice2_78_5
  have t6 := append summand2_78 145 11 _ _ t5 slice2_78_6
  have t7 := append summand2_78 156 11 _ _ t6 slice2_78_7
  have t8 := append summand2_78 167 9 _ _ t7 slice2_78_8
  exact t8

theorem column2_78 : checked lookup 2 ⟨78,by decide +kernel⟩ :=
  checked_from_parts lookup 2 point2_78 _ full2_78 (by decide +kernel)

end Sic4.Anchor.Measure
