import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_25 : Fin (Pivots.extra 1) := ⟨25,by decide +kernel⟩
private def summand1_25 := stripe lookup 1 point1_25

private def pieces1_25 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_25 u.1 u.2)

private def piece1_25 (j : ℕ) := pieces1_25.getD j 0

private theorem slice1_25_0 : partSum summand1_25 0 59 = piece1_25 0 := by
  decide +kernel

private theorem slice1_25_1 : partSum summand1_25 59 25 = piece1_25 1 := by
  decide +kernel

private theorem slice1_25_2 : partSum summand1_25 84 19 = piece1_25 2 := by
  decide +kernel

private theorem slice1_25_3 : partSum summand1_25 103 16 = piece1_25 3 := by
  decide +kernel

private theorem slice1_25_4 : partSum summand1_25 119 14 = piece1_25 4 := by
  decide +kernel

private theorem slice1_25_5 : partSum summand1_25 133 12 = piece1_25 5 := by
  decide +kernel

private theorem slice1_25_6 : partSum summand1_25 145 11 = piece1_25 6 := by
  decide +kernel

private theorem slice1_25_7 : partSum summand1_25 156 11 = piece1_25 7 := by
  decide +kernel

private theorem slice1_25_8 : partSum summand1_25 167 10 = piece1_25 8 := by
  decide +kernel

private theorem slice1_25_9 : partSum summand1_25 177 9 = piece1_25 9 := by
  decide +kernel

private theorem slice1_25_10 : partSum summand1_25 186 9 = piece1_25 10 := by
  decide +kernel

private theorem slice1_25_11 : partSum summand1_25 195 9 = piece1_25 11 := by
  decide +kernel

private theorem slice1_25_12 : partSum summand1_25 204 8 = piece1_25 12 := by
  decide +kernel

private theorem slice1_25_13 : partSum summand1_25 212 8 = piece1_25 13 := by
  decide +kernel

private theorem slice1_25_14 : partSum summand1_25 220 2 = piece1_25 14 := by
  decide +kernel

private theorem full1_25 : partSum summand1_25 0 222 =
    piece1_25 0 + piece1_25 1 + piece1_25 2 + piece1_25 3 + piece1_25 4 + piece1_25 5 + piece1_25 6 + piece1_25 7 + piece1_25 8 + piece1_25 9 + piece1_25 10 + piece1_25 11 + piece1_25 12 + piece1_25 13 + piece1_25 14 := by
  have t1 := append summand1_25 59 25 _ _ slice1_25_0 slice1_25_1
  have t2 := append summand1_25 84 19 _ _ t1 slice1_25_2
  have t3 := append summand1_25 103 16 _ _ t2 slice1_25_3
  have t4 := append summand1_25 119 14 _ _ t3 slice1_25_4
  have t5 := append summand1_25 133 12 _ _ t4 slice1_25_5
  have t6 := append summand1_25 145 11 _ _ t5 slice1_25_6
  have t7 := append summand1_25 156 11 _ _ t6 slice1_25_7
  have t8 := append summand1_25 167 10 _ _ t7 slice1_25_8
  have t9 := append summand1_25 177 9 _ _ t8 slice1_25_9
  have t10 := append summand1_25 186 9 _ _ t9 slice1_25_10
  have t11 := append summand1_25 195 9 _ _ t10 slice1_25_11
  have t12 := append summand1_25 204 8 _ _ t11 slice1_25_12
  have t13 := append summand1_25 212 8 _ _ t12 slice1_25_13
  have t14 := append summand1_25 220 2 _ _ t13 slice1_25_14
  exact t14

theorem column1_25 : checked lookup 1 ⟨25,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_25 _ full1_25 (by decide +kernel)

end Sic4.Anchor.Measure
