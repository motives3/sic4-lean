import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_129 : Fin (Pivots.extra 1) := ⟨129,by decide +kernel⟩
private def summand1_129 := stripe lookup 1 point1_129

private def pieces1_129 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_129 u.1 u.2)

private def piece1_129 (j : ℕ) := pieces1_129.getD j 0

private theorem slice1_129_0 : partSum summand1_129 0 59 = piece1_129 0 := by
  decide +kernel

private theorem slice1_129_1 : partSum summand1_129 59 25 = piece1_129 1 := by
  decide +kernel

private theorem slice1_129_2 : partSum summand1_129 84 19 = piece1_129 2 := by
  decide +kernel

private theorem slice1_129_3 : partSum summand1_129 103 16 = piece1_129 3 := by
  decide +kernel

private theorem slice1_129_4 : partSum summand1_129 119 14 = piece1_129 4 := by
  decide +kernel

private theorem slice1_129_5 : partSum summand1_129 133 12 = piece1_129 5 := by
  decide +kernel

private theorem slice1_129_6 : partSum summand1_129 145 11 = piece1_129 6 := by
  decide +kernel

private theorem slice1_129_7 : partSum summand1_129 156 11 = piece1_129 7 := by
  decide +kernel

private theorem slice1_129_8 : partSum summand1_129 167 10 = piece1_129 8 := by
  decide +kernel

private theorem slice1_129_9 : partSum summand1_129 177 9 = piece1_129 9 := by
  decide +kernel

private theorem slice1_129_10 : partSum summand1_129 186 9 = piece1_129 10 := by
  decide +kernel

private theorem slice1_129_11 : partSum summand1_129 195 9 = piece1_129 11 := by
  decide +kernel

private theorem slice1_129_12 : partSum summand1_129 204 8 = piece1_129 12 := by
  decide +kernel

private theorem slice1_129_13 : partSum summand1_129 212 8 = piece1_129 13 := by
  decide +kernel

private theorem slice1_129_14 : partSum summand1_129 220 2 = piece1_129 14 := by
  decide +kernel

private theorem full1_129 : partSum summand1_129 0 222 =
    piece1_129 0 + piece1_129 1 + piece1_129 2 + piece1_129 3 + piece1_129 4 + piece1_129 5 + piece1_129 6 + piece1_129 7 + piece1_129 8 + piece1_129 9 + piece1_129 10 + piece1_129 11 + piece1_129 12 + piece1_129 13 + piece1_129 14 := by
  have t1 := append summand1_129 59 25 _ _ slice1_129_0 slice1_129_1
  have t2 := append summand1_129 84 19 _ _ t1 slice1_129_2
  have t3 := append summand1_129 103 16 _ _ t2 slice1_129_3
  have t4 := append summand1_129 119 14 _ _ t3 slice1_129_4
  have t5 := append summand1_129 133 12 _ _ t4 slice1_129_5
  have t6 := append summand1_129 145 11 _ _ t5 slice1_129_6
  have t7 := append summand1_129 156 11 _ _ t6 slice1_129_7
  have t8 := append summand1_129 167 10 _ _ t7 slice1_129_8
  have t9 := append summand1_129 177 9 _ _ t8 slice1_129_9
  have t10 := append summand1_129 186 9 _ _ t9 slice1_129_10
  have t11 := append summand1_129 195 9 _ _ t10 slice1_129_11
  have t12 := append summand1_129 204 8 _ _ t11 slice1_129_12
  have t13 := append summand1_129 212 8 _ _ t12 slice1_129_13
  have t14 := append summand1_129 220 2 _ _ t13 slice1_129_14
  exact t14

theorem column1_129 : checked lookup 1 ⟨129,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_129 _ full1_129 (by decide +kernel)

end Sic4.Anchor.Measure
