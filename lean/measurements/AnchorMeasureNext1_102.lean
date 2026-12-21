import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_102 : Fin (Pivots.extra 1) := ⟨102,by decide +kernel⟩
private def summand1_102 := stripe lookup 1 point1_102

private def pieces1_102 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_102 u.1 u.2)

private def piece1_102 (j : ℕ) := pieces1_102.getD j 0

private theorem slice1_102_0 : partSum summand1_102 0 59 = piece1_102 0 := by
  decide +kernel

private theorem slice1_102_1 : partSum summand1_102 59 25 = piece1_102 1 := by
  decide +kernel

private theorem slice1_102_2 : partSum summand1_102 84 19 = piece1_102 2 := by
  decide +kernel

private theorem slice1_102_3 : partSum summand1_102 103 16 = piece1_102 3 := by
  decide +kernel

private theorem slice1_102_4 : partSum summand1_102 119 14 = piece1_102 4 := by
  decide +kernel

private theorem slice1_102_5 : partSum summand1_102 133 12 = piece1_102 5 := by
  decide +kernel

private theorem slice1_102_6 : partSum summand1_102 145 11 = piece1_102 6 := by
  decide +kernel

private theorem slice1_102_7 : partSum summand1_102 156 11 = piece1_102 7 := by
  decide +kernel

private theorem slice1_102_8 : partSum summand1_102 167 10 = piece1_102 8 := by
  decide +kernel

private theorem slice1_102_9 : partSum summand1_102 177 9 = piece1_102 9 := by
  decide +kernel

private theorem slice1_102_10 : partSum summand1_102 186 9 = piece1_102 10 := by
  decide +kernel

private theorem slice1_102_11 : partSum summand1_102 195 9 = piece1_102 11 := by
  decide +kernel

private theorem slice1_102_12 : partSum summand1_102 204 8 = piece1_102 12 := by
  decide +kernel

private theorem slice1_102_13 : partSum summand1_102 212 8 = piece1_102 13 := by
  decide +kernel

private theorem slice1_102_14 : partSum summand1_102 220 2 = piece1_102 14 := by
  decide +kernel

private theorem full1_102 : partSum summand1_102 0 222 =
    piece1_102 0 + piece1_102 1 + piece1_102 2 + piece1_102 3 + piece1_102 4 + piece1_102 5 + piece1_102 6 + piece1_102 7 + piece1_102 8 + piece1_102 9 + piece1_102 10 + piece1_102 11 + piece1_102 12 + piece1_102 13 + piece1_102 14 := by
  have t1 := append summand1_102 59 25 _ _ slice1_102_0 slice1_102_1
  have t2 := append summand1_102 84 19 _ _ t1 slice1_102_2
  have t3 := append summand1_102 103 16 _ _ t2 slice1_102_3
  have t4 := append summand1_102 119 14 _ _ t3 slice1_102_4
  have t5 := append summand1_102 133 12 _ _ t4 slice1_102_5
  have t6 := append summand1_102 145 11 _ _ t5 slice1_102_6
  have t7 := append summand1_102 156 11 _ _ t6 slice1_102_7
  have t8 := append summand1_102 167 10 _ _ t7 slice1_102_8
  have t9 := append summand1_102 177 9 _ _ t8 slice1_102_9
  have t10 := append summand1_102 186 9 _ _ t9 slice1_102_10
  have t11 := append summand1_102 195 9 _ _ t10 slice1_102_11
  have t12 := append summand1_102 204 8 _ _ t11 slice1_102_12
  have t13 := append summand1_102 212 8 _ _ t12 slice1_102_13
  have t14 := append summand1_102 220 2 _ _ t13 slice1_102_14
  exact t14

theorem column1_102 : checked lookup 1 ⟨102,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_102 _ full1_102 (by decide +kernel)

end Sic4.Anchor.Measure
