import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point1_117 : Fin (Pivots.extra 1) := ⟨117,by decide +kernel⟩
private def summand1_117 := stripe lookup 1 point1_117

private def pieces1_117 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand1_117 u.1 u.2)

private def piece1_117 (j : ℕ) := pieces1_117.getD j 0

private theorem slice1_117_0 : partSum summand1_117 0 59 = piece1_117 0 := by
  decide +kernel

private theorem slice1_117_1 : partSum summand1_117 59 25 = piece1_117 1 := by
  decide +kernel

private theorem slice1_117_2 : partSum summand1_117 84 19 = piece1_117 2 := by
  decide +kernel

private theorem slice1_117_3 : partSum summand1_117 103 16 = piece1_117 3 := by
  decide +kernel

private theorem slice1_117_4 : partSum summand1_117 119 14 = piece1_117 4 := by
  decide +kernel

private theorem slice1_117_5 : partSum summand1_117 133 12 = piece1_117 5 := by
  decide +kernel

private theorem slice1_117_6 : partSum summand1_117 145 11 = piece1_117 6 := by
  decide +kernel

private theorem slice1_117_7 : partSum summand1_117 156 11 = piece1_117 7 := by
  decide +kernel

private theorem slice1_117_8 : partSum summand1_117 167 10 = piece1_117 8 := by
  decide +kernel

private theorem slice1_117_9 : partSum summand1_117 177 9 = piece1_117 9 := by
  decide +kernel

private theorem slice1_117_10 : partSum summand1_117 186 9 = piece1_117 10 := by
  decide +kernel

private theorem slice1_117_11 : partSum summand1_117 195 9 = piece1_117 11 := by
  decide +kernel

private theorem slice1_117_12 : partSum summand1_117 204 8 = piece1_117 12 := by
  decide +kernel

private theorem slice1_117_13 : partSum summand1_117 212 8 = piece1_117 13 := by
  decide +kernel

private theorem slice1_117_14 : partSum summand1_117 220 2 = piece1_117 14 := by
  decide +kernel

private theorem full1_117 : partSum summand1_117 0 222 =
    piece1_117 0 + piece1_117 1 + piece1_117 2 + piece1_117 3 + piece1_117 4 + piece1_117 5 + piece1_117 6 + piece1_117 7 + piece1_117 8 + piece1_117 9 + piece1_117 10 + piece1_117 11 + piece1_117 12 + piece1_117 13 + piece1_117 14 := by
  have t1 := append summand1_117 59 25 _ _ slice1_117_0 slice1_117_1
  have t2 := append summand1_117 84 19 _ _ t1 slice1_117_2
  have t3 := append summand1_117 103 16 _ _ t2 slice1_117_3
  have t4 := append summand1_117 119 14 _ _ t3 slice1_117_4
  have t5 := append summand1_117 133 12 _ _ t4 slice1_117_5
  have t6 := append summand1_117 145 11 _ _ t5 slice1_117_6
  have t7 := append summand1_117 156 11 _ _ t6 slice1_117_7
  have t8 := append summand1_117 167 10 _ _ t7 slice1_117_8
  have t9 := append summand1_117 177 9 _ _ t8 slice1_117_9
  have t10 := append summand1_117 186 9 _ _ t9 slice1_117_10
  have t11 := append summand1_117 195 9 _ _ t10 slice1_117_11
  have t12 := append summand1_117 204 8 _ _ t11 slice1_117_12
  have t13 := append summand1_117 212 8 _ _ t12 slice1_117_13
  have t14 := append summand1_117 220 2 _ _ t13 slice1_117_14
  exact t14

theorem column1_117 : checked lookup 1 ⟨117,by decide +kernel⟩ :=
  checked_from_parts lookup 1 point1_117 _ full1_117 (by decide +kernel)

end Sic4.Anchor.Measure
