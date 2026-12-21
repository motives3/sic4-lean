import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_40 : Fin (Pivots.extra 1) := ⟨40,by decide +kernel⟩
private def summand1_40 := stripe lookup 1 point1_40

private def pieces1_40 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_40 u.1 u.2)

private def piece1_40 (j : ℕ) := pieces1_40.getD j 0

private theorem slice1_40_0 : partSum summand1_40 0 59 = piece1_40 0 := by
  decide +kernel

private theorem slice1_40_1 : partSum summand1_40 59 25 = piece1_40 1 := by
  decide +kernel

private theorem slice1_40_2 : partSum summand1_40 84 19 = piece1_40 2 := by
  decide +kernel

private theorem slice1_40_3 : partSum summand1_40 103 16 = piece1_40 3 := by
  decide +kernel

private theorem slice1_40_4 : partSum summand1_40 119 14 = piece1_40 4 := by
  decide +kernel

private theorem slice1_40_5 : partSum summand1_40 133 12 = piece1_40 5 := by
  decide +kernel

private theorem slice1_40_6 : partSum summand1_40 145 11 = piece1_40 6 := by
  decide +kernel

private theorem slice1_40_7 : partSum summand1_40 156 11 = piece1_40 7 := by
  decide +kernel

private theorem slice1_40_8 : partSum summand1_40 167 10 = piece1_40 8 := by
  decide +kernel

private theorem slice1_40_9 : partSum summand1_40 177 9 = piece1_40 9 := by
  decide +kernel

private theorem slice1_40_10 : partSum summand1_40 186 9 = piece1_40 10 := by
  decide +kernel

private theorem slice1_40_11 : partSum summand1_40 195 9 = piece1_40 11 := by
  decide +kernel

private theorem slice1_40_12 : partSum summand1_40 204 8 = piece1_40 12 := by
  decide +kernel

private theorem slice1_40_13 : partSum summand1_40 212 8 = piece1_40 13 := by
  decide +kernel

private theorem slice1_40_14 : partSum summand1_40 220 2 = piece1_40 14 := by
  decide +kernel

private theorem full1_40 : partSum summand1_40 0 222 =
    piece1_40 0 + piece1_40 1 + piece1_40 2 + piece1_40 3 + piece1_40 4 + piece1_40 5 + piece1_40 6 + piece1_40 7 + piece1_40 8 + piece1_40 9 + piece1_40 10 + piece1_40 11 + piece1_40 12 + piece1_40 13 + piece1_40 14 := by
  have t1 := append summand1_40 59 25 _ _ slice1_40_0 slice1_40_1
  have t2 := append summand1_40 84 19 _ _ t1 slice1_40_2
  have t3 := append summand1_40 103 16 _ _ t2 slice1_40_3
  have t4 := append summand1_40 119 14 _ _ t3 slice1_40_4
  have t5 := append summand1_40 133 12 _ _ t4 slice1_40_5
  have t6 := append summand1_40 145 11 _ _ t5 slice1_40_6
  have t7 := append summand1_40 156 11 _ _ t6 slice1_40_7
  have t8 := append summand1_40 167 10 _ _ t7 slice1_40_8
  have t9 := append summand1_40 177 9 _ _ t8 slice1_40_9
  have t10 := append summand1_40 186 9 _ _ t9 slice1_40_10
  have t11 := append summand1_40 195 9 _ _ t10 slice1_40_11
  have t12 := append summand1_40 204 8 _ _ t11 slice1_40_12
  have t13 := append summand1_40 212 8 _ _ t12 slice1_40_13
  have t14 := append summand1_40 220 2 _ _ t13 slice1_40_14
  exact t14

theorem column1_40 : checked lookup 1 ⟨40,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_40 _ full1_40 (by decide +kernel)

end Sic4.Anchor.Measure
