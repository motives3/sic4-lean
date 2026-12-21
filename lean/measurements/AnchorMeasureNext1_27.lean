import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_27 : Fin (Pivots.extra 1) := ⟨27,by decide +kernel⟩
private def summand1_27 := stripe lookup 1 point1_27

private def pieces1_27 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_27 u.1 u.2)

private def piece1_27 (j : ℕ) := pieces1_27.getD j 0

private theorem slice1_27_0 : partSum summand1_27 0 59 = piece1_27 0 := by
  decide +kernel

private theorem slice1_27_1 : partSum summand1_27 59 25 = piece1_27 1 := by
  decide +kernel

private theorem slice1_27_2 : partSum summand1_27 84 19 = piece1_27 2 := by
  decide +kernel

private theorem slice1_27_3 : partSum summand1_27 103 16 = piece1_27 3 := by
  decide +kernel

private theorem slice1_27_4 : partSum summand1_27 119 14 = piece1_27 4 := by
  decide +kernel

private theorem slice1_27_5 : partSum summand1_27 133 12 = piece1_27 5 := by
  decide +kernel

private theorem slice1_27_6 : partSum summand1_27 145 11 = piece1_27 6 := by
  decide +kernel

private theorem slice1_27_7 : partSum summand1_27 156 11 = piece1_27 7 := by
  decide +kernel

private theorem slice1_27_8 : partSum summand1_27 167 10 = piece1_27 8 := by
  decide +kernel

private theorem slice1_27_9 : partSum summand1_27 177 9 = piece1_27 9 := by
  decide +kernel

private theorem slice1_27_10 : partSum summand1_27 186 9 = piece1_27 10 := by
  decide +kernel

private theorem slice1_27_11 : partSum summand1_27 195 9 = piece1_27 11 := by
  decide +kernel

private theorem slice1_27_12 : partSum summand1_27 204 8 = piece1_27 12 := by
  decide +kernel

private theorem slice1_27_13 : partSum summand1_27 212 8 = piece1_27 13 := by
  decide +kernel

private theorem slice1_27_14 : partSum summand1_27 220 2 = piece1_27 14 := by
  decide +kernel

private theorem full1_27 : partSum summand1_27 0 222 =
    piece1_27 0 + piece1_27 1 + piece1_27 2 + piece1_27 3 + piece1_27 4 + piece1_27 5 + piece1_27 6 + piece1_27 7 + piece1_27 8 + piece1_27 9 + piece1_27 10 + piece1_27 11 + piece1_27 12 + piece1_27 13 + piece1_27 14 := by
  have t1 := append summand1_27 59 25 _ _ slice1_27_0 slice1_27_1
  have t2 := append summand1_27 84 19 _ _ t1 slice1_27_2
  have t3 := append summand1_27 103 16 _ _ t2 slice1_27_3
  have t4 := append summand1_27 119 14 _ _ t3 slice1_27_4
  have t5 := append summand1_27 133 12 _ _ t4 slice1_27_5
  have t6 := append summand1_27 145 11 _ _ t5 slice1_27_6
  have t7 := append summand1_27 156 11 _ _ t6 slice1_27_7
  have t8 := append summand1_27 167 10 _ _ t7 slice1_27_8
  have t9 := append summand1_27 177 9 _ _ t8 slice1_27_9
  have t10 := append summand1_27 186 9 _ _ t9 slice1_27_10
  have t11 := append summand1_27 195 9 _ _ t10 slice1_27_11
  have t12 := append summand1_27 204 8 _ _ t11 slice1_27_12
  have t13 := append summand1_27 212 8 _ _ t12 slice1_27_13
  have t14 := append summand1_27 220 2 _ _ t13 slice1_27_14
  exact t14

theorem column1_27 : checked lookup 1 ⟨27,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_27 _ full1_27 (by decide +kernel)

end Sic4.Anchor.Measure
