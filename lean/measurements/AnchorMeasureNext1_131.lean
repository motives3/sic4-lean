import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_131 : Fin (Pivots.extra 1) := ⟨131,by decide +kernel⟩
private def summand1_131 := stripe lookup 1 point1_131

private def pieces1_131 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_131 u.1 u.2)

private def piece1_131 (j : ℕ) := pieces1_131.getD j 0

private theorem slice1_131_0 : partSum summand1_131 0 59 = piece1_131 0 := by
  decide +kernel

private theorem slice1_131_1 : partSum summand1_131 59 25 = piece1_131 1 := by
  decide +kernel

private theorem slice1_131_2 : partSum summand1_131 84 19 = piece1_131 2 := by
  decide +kernel

private theorem slice1_131_3 : partSum summand1_131 103 16 = piece1_131 3 := by
  decide +kernel

private theorem slice1_131_4 : partSum summand1_131 119 14 = piece1_131 4 := by
  decide +kernel

private theorem slice1_131_5 : partSum summand1_131 133 12 = piece1_131 5 := by
  decide +kernel

private theorem slice1_131_6 : partSum summand1_131 145 11 = piece1_131 6 := by
  decide +kernel

private theorem slice1_131_7 : partSum summand1_131 156 11 = piece1_131 7 := by
  decide +kernel

private theorem slice1_131_8 : partSum summand1_131 167 10 = piece1_131 8 := by
  decide +kernel

private theorem slice1_131_9 : partSum summand1_131 177 9 = piece1_131 9 := by
  decide +kernel

private theorem slice1_131_10 : partSum summand1_131 186 9 = piece1_131 10 := by
  decide +kernel

private theorem slice1_131_11 : partSum summand1_131 195 9 = piece1_131 11 := by
  decide +kernel

private theorem slice1_131_12 : partSum summand1_131 204 8 = piece1_131 12 := by
  decide +kernel

private theorem slice1_131_13 : partSum summand1_131 212 8 = piece1_131 13 := by
  decide +kernel

private theorem slice1_131_14 : partSum summand1_131 220 2 = piece1_131 14 := by
  decide +kernel

private theorem full1_131 : partSum summand1_131 0 222 =
    piece1_131 0 + piece1_131 1 + piece1_131 2 + piece1_131 3 + piece1_131 4 + piece1_131 5 + piece1_131 6 + piece1_131 7 + piece1_131 8 + piece1_131 9 + piece1_131 10 + piece1_131 11 + piece1_131 12 + piece1_131 13 + piece1_131 14 := by
  have t1 := append summand1_131 59 25 _ _ slice1_131_0 slice1_131_1
  have t2 := append summand1_131 84 19 _ _ t1 slice1_131_2
  have t3 := append summand1_131 103 16 _ _ t2 slice1_131_3
  have t4 := append summand1_131 119 14 _ _ t3 slice1_131_4
  have t5 := append summand1_131 133 12 _ _ t4 slice1_131_5
  have t6 := append summand1_131 145 11 _ _ t5 slice1_131_6
  have t7 := append summand1_131 156 11 _ _ t6 slice1_131_7
  have t8 := append summand1_131 167 10 _ _ t7 slice1_131_8
  have t9 := append summand1_131 177 9 _ _ t8 slice1_131_9
  have t10 := append summand1_131 186 9 _ _ t9 slice1_131_10
  have t11 := append summand1_131 195 9 _ _ t10 slice1_131_11
  have t12 := append summand1_131 204 8 _ _ t11 slice1_131_12
  have t13 := append summand1_131 212 8 _ _ t12 slice1_131_13
  have t14 := append summand1_131 220 2 _ _ t13 slice1_131_14
  exact t14

theorem column1_131 : checked lookup 1 ⟨131,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_131 _ full1_131 (by decide +kernel)

end Sic4.Anchor.Measure
