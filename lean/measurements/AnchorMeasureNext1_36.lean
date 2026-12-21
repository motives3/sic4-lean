import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_36 : Fin (Pivots.extra 1) := ⟨36,by decide +kernel⟩
private def summand1_36 := stripe lookup 1 point1_36

private def pieces1_36 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_36 u.1 u.2)

private def piece1_36 (j : ℕ) := pieces1_36.getD j 0

private theorem slice1_36_0 : partSum summand1_36 0 59 = piece1_36 0 := by
  decide +kernel

private theorem slice1_36_1 : partSum summand1_36 59 25 = piece1_36 1 := by
  decide +kernel

private theorem slice1_36_2 : partSum summand1_36 84 19 = piece1_36 2 := by
  decide +kernel

private theorem slice1_36_3 : partSum summand1_36 103 16 = piece1_36 3 := by
  decide +kernel

private theorem slice1_36_4 : partSum summand1_36 119 14 = piece1_36 4 := by
  decide +kernel

private theorem slice1_36_5 : partSum summand1_36 133 12 = piece1_36 5 := by
  decide +kernel

private theorem slice1_36_6 : partSum summand1_36 145 11 = piece1_36 6 := by
  decide +kernel

private theorem slice1_36_7 : partSum summand1_36 156 11 = piece1_36 7 := by
  decide +kernel

private theorem slice1_36_8 : partSum summand1_36 167 10 = piece1_36 8 := by
  decide +kernel

private theorem slice1_36_9 : partSum summand1_36 177 9 = piece1_36 9 := by
  decide +kernel

private theorem slice1_36_10 : partSum summand1_36 186 9 = piece1_36 10 := by
  decide +kernel

private theorem slice1_36_11 : partSum summand1_36 195 9 = piece1_36 11 := by
  decide +kernel

private theorem slice1_36_12 : partSum summand1_36 204 8 = piece1_36 12 := by
  decide +kernel

private theorem slice1_36_13 : partSum summand1_36 212 8 = piece1_36 13 := by
  decide +kernel

private theorem slice1_36_14 : partSum summand1_36 220 2 = piece1_36 14 := by
  decide +kernel

private theorem full1_36 : partSum summand1_36 0 222 =
    piece1_36 0 + piece1_36 1 + piece1_36 2 + piece1_36 3 + piece1_36 4 + piece1_36 5 + piece1_36 6 + piece1_36 7 + piece1_36 8 + piece1_36 9 + piece1_36 10 + piece1_36 11 + piece1_36 12 + piece1_36 13 + piece1_36 14 := by
  have t1 := append summand1_36 59 25 _ _ slice1_36_0 slice1_36_1
  have t2 := append summand1_36 84 19 _ _ t1 slice1_36_2
  have t3 := append summand1_36 103 16 _ _ t2 slice1_36_3
  have t4 := append summand1_36 119 14 _ _ t3 slice1_36_4
  have t5 := append summand1_36 133 12 _ _ t4 slice1_36_5
  have t6 := append summand1_36 145 11 _ _ t5 slice1_36_6
  have t7 := append summand1_36 156 11 _ _ t6 slice1_36_7
  have t8 := append summand1_36 167 10 _ _ t7 slice1_36_8
  have t9 := append summand1_36 177 9 _ _ t8 slice1_36_9
  have t10 := append summand1_36 186 9 _ _ t9 slice1_36_10
  have t11 := append summand1_36 195 9 _ _ t10 slice1_36_11
  have t12 := append summand1_36 204 8 _ _ t11 slice1_36_12
  have t13 := append summand1_36 212 8 _ _ t12 slice1_36_13
  have t14 := append summand1_36 220 2 _ _ t13 slice1_36_14
  exact t14

theorem column1_36 : checked lookup 1 ⟨36,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_36 _ full1_36 (by decide +kernel)

end Sic4.Anchor.Measure
