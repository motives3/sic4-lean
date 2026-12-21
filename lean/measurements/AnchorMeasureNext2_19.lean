import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point2_19 : Fin (Pivots.extra 2) := ⟨19,by decide +kernel⟩
private def summand2_19 := stripe lookup 2 point2_19

private def pieces2_19 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,9)
    ] : List (ℕ × ℕ)).map fun u => partSum summand2_19 u.1 u.2)

private def piece2_19 (j : ℕ) := pieces2_19.getD j 0

private theorem slice2_19_0 : partSum summand2_19 0 59 = piece2_19 0 := by
  decide +kernel

private theorem slice2_19_1 : partSum summand2_19 59 25 = piece2_19 1 := by
  decide +kernel

private theorem slice2_19_2 : partSum summand2_19 84 19 = piece2_19 2 := by
  decide +kernel

private theorem slice2_19_3 : partSum summand2_19 103 16 = piece2_19 3 := by
  decide +kernel

private theorem slice2_19_4 : partSum summand2_19 119 14 = piece2_19 4 := by
  decide +kernel

private theorem slice2_19_5 : partSum summand2_19 133 12 = piece2_19 5 := by
  decide +kernel

private theorem slice2_19_6 : partSum summand2_19 145 11 = piece2_19 6 := by
  decide +kernel

private theorem slice2_19_7 : partSum summand2_19 156 11 = piece2_19 7 := by
  decide +kernel

private theorem slice2_19_8 : partSum summand2_19 167 9 = piece2_19 8 := by
  decide +kernel

private theorem full2_19 : partSum summand2_19 0 176 =
    piece2_19 0 + piece2_19 1 + piece2_19 2 + piece2_19 3 + piece2_19 4 + piece2_19 5 + piece2_19 6 + piece2_19 7 + piece2_19 8 := by
  have t1 := append summand2_19 59 25 _ _ slice2_19_0 slice2_19_1
  have t2 := append summand2_19 84 19 _ _ t1 slice2_19_2
  have t3 := append summand2_19 103 16 _ _ t2 slice2_19_3
  have t4 := append summand2_19 119 14 _ _ t3 slice2_19_4
  have t5 := append summand2_19 133 12 _ _ t4 slice2_19_5
  have t6 := append summand2_19 145 11 _ _ t5 slice2_19_6
  have t7 := append summand2_19 156 11 _ _ t6 slice2_19_7
  have t8 := append summand2_19 167 9 _ _ t7 slice2_19_8
  exact t8

theorem column2_19 : checked lookup 2 ⟨19,by decide +kernel⟩ :=
  checked_from_parts lookup 2 point2_19 _ full2_19 (by decide +kernel)

end Sic4.Anchor.Measure
