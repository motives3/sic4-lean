import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_39 : Fin (Pivots.extra 1) := ⟨39,by decide +kernel⟩
private def summand1_39 := stripe lookup 1 point1_39

private def pieces1_39 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_39 u.1 u.2)

private def piece1_39 (j : ℕ) := pieces1_39.getD j 0

private theorem slice1_39_0 : partSum summand1_39 0 59 = piece1_39 0 := by
  decide +kernel

private theorem slice1_39_1 : partSum summand1_39 59 25 = piece1_39 1 := by
  decide +kernel

private theorem slice1_39_2 : partSum summand1_39 84 19 = piece1_39 2 := by
  decide +kernel

private theorem slice1_39_3 : partSum summand1_39 103 16 = piece1_39 3 := by
  decide +kernel

private theorem slice1_39_4 : partSum summand1_39 119 14 = piece1_39 4 := by
  decide +kernel

private theorem slice1_39_5 : partSum summand1_39 133 12 = piece1_39 5 := by
  decide +kernel

private theorem slice1_39_6 : partSum summand1_39 145 11 = piece1_39 6 := by
  decide +kernel

private theorem slice1_39_7 : partSum summand1_39 156 11 = piece1_39 7 := by
  decide +kernel

private theorem slice1_39_8 : partSum summand1_39 167 10 = piece1_39 8 := by
  decide +kernel

private theorem slice1_39_9 : partSum summand1_39 177 9 = piece1_39 9 := by
  decide +kernel

private theorem slice1_39_10 : partSum summand1_39 186 9 = piece1_39 10 := by
  decide +kernel

private theorem slice1_39_11 : partSum summand1_39 195 9 = piece1_39 11 := by
  decide +kernel

private theorem slice1_39_12 : partSum summand1_39 204 8 = piece1_39 12 := by
  decide +kernel

private theorem slice1_39_13 : partSum summand1_39 212 8 = piece1_39 13 := by
  decide +kernel

private theorem slice1_39_14 : partSum summand1_39 220 2 = piece1_39 14 := by
  decide +kernel

private theorem full1_39 : partSum summand1_39 0 222 =
    piece1_39 0 + piece1_39 1 + piece1_39 2 + piece1_39 3 + piece1_39 4 + piece1_39 5 + piece1_39 6 + piece1_39 7 + piece1_39 8 + piece1_39 9 + piece1_39 10 + piece1_39 11 + piece1_39 12 + piece1_39 13 + piece1_39 14 := by
  have t1 := append summand1_39 59 25 _ _ slice1_39_0 slice1_39_1
  have t2 := append summand1_39 84 19 _ _ t1 slice1_39_2
  have t3 := append summand1_39 103 16 _ _ t2 slice1_39_3
  have t4 := append summand1_39 119 14 _ _ t3 slice1_39_4
  have t5 := append summand1_39 133 12 _ _ t4 slice1_39_5
  have t6 := append summand1_39 145 11 _ _ t5 slice1_39_6
  have t7 := append summand1_39 156 11 _ _ t6 slice1_39_7
  have t8 := append summand1_39 167 10 _ _ t7 slice1_39_8
  have t9 := append summand1_39 177 9 _ _ t8 slice1_39_9
  have t10 := append summand1_39 186 9 _ _ t9 slice1_39_10
  have t11 := append summand1_39 195 9 _ _ t10 slice1_39_11
  have t12 := append summand1_39 204 8 _ _ t11 slice1_39_12
  have t13 := append summand1_39 212 8 _ _ t12 slice1_39_13
  have t14 := append summand1_39 220 2 _ _ t13 slice1_39_14
  exact t14

theorem column1_39 : checked lookup 1 ⟨39,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_39 _ full1_39 (by decide +kernel)

end Sic4.Anchor.Measure
