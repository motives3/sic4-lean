import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_107 : Fin (Pivots.extra 1) := ⟨107,by decide +kernel⟩
private def summand1_107 := stripe lookup 1 point1_107

private def pieces1_107 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_107 u.1 u.2)

private def piece1_107 (j : ℕ) := pieces1_107.getD j 0

private theorem slice1_107_0 : partSum summand1_107 0 59 = piece1_107 0 := by
  decide +kernel

private theorem slice1_107_1 : partSum summand1_107 59 25 = piece1_107 1 := by
  decide +kernel

private theorem slice1_107_2 : partSum summand1_107 84 19 = piece1_107 2 := by
  decide +kernel

private theorem slice1_107_3 : partSum summand1_107 103 16 = piece1_107 3 := by
  decide +kernel

private theorem slice1_107_4 : partSum summand1_107 119 14 = piece1_107 4 := by
  decide +kernel

private theorem slice1_107_5 : partSum summand1_107 133 12 = piece1_107 5 := by
  decide +kernel

private theorem slice1_107_6 : partSum summand1_107 145 11 = piece1_107 6 := by
  decide +kernel

private theorem slice1_107_7 : partSum summand1_107 156 11 = piece1_107 7 := by
  decide +kernel

private theorem slice1_107_8 : partSum summand1_107 167 10 = piece1_107 8 := by
  decide +kernel

private theorem slice1_107_9 : partSum summand1_107 177 9 = piece1_107 9 := by
  decide +kernel

private theorem slice1_107_10 : partSum summand1_107 186 9 = piece1_107 10 := by
  decide +kernel

private theorem slice1_107_11 : partSum summand1_107 195 9 = piece1_107 11 := by
  decide +kernel

private theorem slice1_107_12 : partSum summand1_107 204 8 = piece1_107 12 := by
  decide +kernel

private theorem slice1_107_13 : partSum summand1_107 212 8 = piece1_107 13 := by
  decide +kernel

private theorem slice1_107_14 : partSum summand1_107 220 2 = piece1_107 14 := by
  decide +kernel

private theorem full1_107 : partSum summand1_107 0 222 =
    piece1_107 0 + piece1_107 1 + piece1_107 2 + piece1_107 3 + piece1_107 4 + piece1_107 5 + piece1_107 6 + piece1_107 7 + piece1_107 8 + piece1_107 9 + piece1_107 10 + piece1_107 11 + piece1_107 12 + piece1_107 13 + piece1_107 14 := by
  have t1 := append summand1_107 59 25 _ _ slice1_107_0 slice1_107_1
  have t2 := append summand1_107 84 19 _ _ t1 slice1_107_2
  have t3 := append summand1_107 103 16 _ _ t2 slice1_107_3
  have t4 := append summand1_107 119 14 _ _ t3 slice1_107_4
  have t5 := append summand1_107 133 12 _ _ t4 slice1_107_5
  have t6 := append summand1_107 145 11 _ _ t5 slice1_107_6
  have t7 := append summand1_107 156 11 _ _ t6 slice1_107_7
  have t8 := append summand1_107 167 10 _ _ t7 slice1_107_8
  have t9 := append summand1_107 177 9 _ _ t8 slice1_107_9
  have t10 := append summand1_107 186 9 _ _ t9 slice1_107_10
  have t11 := append summand1_107 195 9 _ _ t10 slice1_107_11
  have t12 := append summand1_107 204 8 _ _ t11 slice1_107_12
  have t13 := append summand1_107 212 8 _ _ t12 slice1_107_13
  have t14 := append summand1_107 220 2 _ _ t13 slice1_107_14
  exact t14

theorem column1_107 : checked lookup 1 ⟨107,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_107 _ full1_107 (by decide +kernel)

end Sic4.Anchor.Measure
