import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_105 : Fin (Pivots.extra 1) := ⟨105,by decide +kernel⟩
private def summand1_105 := stripe lookup 1 point1_105

private def pieces1_105 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_105 u.1 u.2)

private def piece1_105 (j : ℕ) := pieces1_105.getD j 0

private theorem slice1_105_0 : partSum summand1_105 0 59 = piece1_105 0 := by
  decide +kernel

private theorem slice1_105_1 : partSum summand1_105 59 25 = piece1_105 1 := by
  decide +kernel

private theorem slice1_105_2 : partSum summand1_105 84 19 = piece1_105 2 := by
  decide +kernel

private theorem slice1_105_3 : partSum summand1_105 103 16 = piece1_105 3 := by
  decide +kernel

private theorem slice1_105_4 : partSum summand1_105 119 14 = piece1_105 4 := by
  decide +kernel

private theorem slice1_105_5 : partSum summand1_105 133 12 = piece1_105 5 := by
  decide +kernel

private theorem slice1_105_6 : partSum summand1_105 145 11 = piece1_105 6 := by
  decide +kernel

private theorem slice1_105_7 : partSum summand1_105 156 11 = piece1_105 7 := by
  decide +kernel

private theorem slice1_105_8 : partSum summand1_105 167 10 = piece1_105 8 := by
  decide +kernel

private theorem slice1_105_9 : partSum summand1_105 177 9 = piece1_105 9 := by
  decide +kernel

private theorem slice1_105_10 : partSum summand1_105 186 9 = piece1_105 10 := by
  decide +kernel

private theorem slice1_105_11 : partSum summand1_105 195 9 = piece1_105 11 := by
  decide +kernel

private theorem slice1_105_12 : partSum summand1_105 204 8 = piece1_105 12 := by
  decide +kernel

private theorem slice1_105_13 : partSum summand1_105 212 8 = piece1_105 13 := by
  decide +kernel

private theorem slice1_105_14 : partSum summand1_105 220 2 = piece1_105 14 := by
  decide +kernel

private theorem full1_105 : partSum summand1_105 0 222 =
    piece1_105 0 + piece1_105 1 + piece1_105 2 + piece1_105 3 + piece1_105 4 + piece1_105 5 + piece1_105 6 + piece1_105 7 + piece1_105 8 + piece1_105 9 + piece1_105 10 + piece1_105 11 + piece1_105 12 + piece1_105 13 + piece1_105 14 := by
  have t1 := append summand1_105 59 25 _ _ slice1_105_0 slice1_105_1
  have t2 := append summand1_105 84 19 _ _ t1 slice1_105_2
  have t3 := append summand1_105 103 16 _ _ t2 slice1_105_3
  have t4 := append summand1_105 119 14 _ _ t3 slice1_105_4
  have t5 := append summand1_105 133 12 _ _ t4 slice1_105_5
  have t6 := append summand1_105 145 11 _ _ t5 slice1_105_6
  have t7 := append summand1_105 156 11 _ _ t6 slice1_105_7
  have t8 := append summand1_105 167 10 _ _ t7 slice1_105_8
  have t9 := append summand1_105 177 9 _ _ t8 slice1_105_9
  have t10 := append summand1_105 186 9 _ _ t9 slice1_105_10
  have t11 := append summand1_105 195 9 _ _ t10 slice1_105_11
  have t12 := append summand1_105 204 8 _ _ t11 slice1_105_12
  have t13 := append summand1_105 212 8 _ _ t12 slice1_105_13
  have t14 := append summand1_105 220 2 _ _ t13 slice1_105_14
  exact t14

theorem column1_105 : checked lookup 1 ⟨105,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_105 _ full1_105 (by decide +kernel)

end Sic4.Anchor.Measure
