import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_9 : Fin (Pivots.extra 1) := ⟨9,by decide +kernel⟩
private def summand1_9 := stripe lookup 1 point1_9

private def pieces1_9 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_9 u.1 u.2)

private def piece1_9 (j : ℕ) := pieces1_9.getD j 0

private theorem slice1_9_0 : partSum summand1_9 0 59 = piece1_9 0 := by
  decide +kernel

private theorem slice1_9_1 : partSum summand1_9 59 25 = piece1_9 1 := by
  decide +kernel

private theorem slice1_9_2 : partSum summand1_9 84 19 = piece1_9 2 := by
  decide +kernel

private theorem slice1_9_3 : partSum summand1_9 103 16 = piece1_9 3 := by
  decide +kernel

private theorem slice1_9_4 : partSum summand1_9 119 14 = piece1_9 4 := by
  decide +kernel

private theorem slice1_9_5 : partSum summand1_9 133 12 = piece1_9 5 := by
  decide +kernel

private theorem slice1_9_6 : partSum summand1_9 145 11 = piece1_9 6 := by
  decide +kernel

private theorem slice1_9_7 : partSum summand1_9 156 11 = piece1_9 7 := by
  decide +kernel

private theorem slice1_9_8 : partSum summand1_9 167 10 = piece1_9 8 := by
  decide +kernel

private theorem slice1_9_9 : partSum summand1_9 177 9 = piece1_9 9 := by
  decide +kernel

private theorem slice1_9_10 : partSum summand1_9 186 9 = piece1_9 10 := by
  decide +kernel

private theorem slice1_9_11 : partSum summand1_9 195 9 = piece1_9 11 := by
  decide +kernel

private theorem slice1_9_12 : partSum summand1_9 204 8 = piece1_9 12 := by
  decide +kernel

private theorem slice1_9_13 : partSum summand1_9 212 8 = piece1_9 13 := by
  decide +kernel

private theorem slice1_9_14 : partSum summand1_9 220 2 = piece1_9 14 := by
  decide +kernel

private theorem full1_9 : partSum summand1_9 0 222 =
    piece1_9 0 + piece1_9 1 + piece1_9 2 + piece1_9 3 + piece1_9 4 + piece1_9 5 + piece1_9 6 + piece1_9 7 + piece1_9 8 + piece1_9 9 + piece1_9 10 + piece1_9 11 + piece1_9 12 + piece1_9 13 + piece1_9 14 := by
  have t1 := append summand1_9 59 25 _ _ slice1_9_0 slice1_9_1
  have t2 := append summand1_9 84 19 _ _ t1 slice1_9_2
  have t3 := append summand1_9 103 16 _ _ t2 slice1_9_3
  have t4 := append summand1_9 119 14 _ _ t3 slice1_9_4
  have t5 := append summand1_9 133 12 _ _ t4 slice1_9_5
  have t6 := append summand1_9 145 11 _ _ t5 slice1_9_6
  have t7 := append summand1_9 156 11 _ _ t6 slice1_9_7
  have t8 := append summand1_9 167 10 _ _ t7 slice1_9_8
  have t9 := append summand1_9 177 9 _ _ t8 slice1_9_9
  have t10 := append summand1_9 186 9 _ _ t9 slice1_9_10
  have t11 := append summand1_9 195 9 _ _ t10 slice1_9_11
  have t12 := append summand1_9 204 8 _ _ t11 slice1_9_12
  have t13 := append summand1_9 212 8 _ _ t12 slice1_9_13
  have t14 := append summand1_9 220 2 _ _ t13 slice1_9_14
  exact t14

theorem column1_9 : checked lookup 1 ⟨9,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_9 _ full1_9 (by decide +kernel)

end Sic4.Anchor.Measure
