import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_1 : Fin (Pivots.extra 0) := ⟨1,by decide +kernel⟩
private def summand0_1 := stripe lookup 0 point0_1

private def pieces0_1 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_1 u.1 u.2)

private def piece0_1 (j : ℕ) := pieces0_1.getD j 0

private theorem slice0_1_0 : partSum summand0_1 0 59 = piece0_1 0 := by
  decide +kernel

private theorem slice0_1_1 : partSum summand0_1 59 25 = piece0_1 1 := by
  decide +kernel

private theorem slice0_1_2 : partSum summand0_1 84 19 = piece0_1 2 := by
  decide +kernel

private theorem slice0_1_3 : partSum summand0_1 103 16 = piece0_1 3 := by
  decide +kernel

private theorem slice0_1_4 : partSum summand0_1 119 14 = piece0_1 4 := by
  decide +kernel

private theorem slice0_1_5 : partSum summand0_1 133 12 = piece0_1 5 := by
  decide +kernel

private theorem slice0_1_6 : partSum summand0_1 145 11 = piece0_1 6 := by
  decide +kernel

private theorem slice0_1_7 : partSum summand0_1 156 11 = piece0_1 7 := by
  decide +kernel

private theorem slice0_1_8 : partSum summand0_1 167 10 = piece0_1 8 := by
  decide +kernel

private theorem slice0_1_9 : partSum summand0_1 177 9 = piece0_1 9 := by
  decide +kernel

private theorem slice0_1_10 : partSum summand0_1 186 9 = piece0_1 10 := by
  decide +kernel

private theorem slice0_1_11 : partSum summand0_1 195 9 = piece0_1 11 := by
  decide +kernel

private theorem slice0_1_12 : partSum summand0_1 204 8 = piece0_1 12 := by
  decide +kernel

private theorem slice0_1_13 : partSum summand0_1 212 8 = piece0_1 13 := by
  decide +kernel

private theorem slice0_1_14 : partSum summand0_1 220 8 = piece0_1 14 := by
  decide +kernel

private theorem slice0_1_15 : partSum summand0_1 228 7 = piece0_1 15 := by
  decide +kernel

private theorem slice0_1_16 : partSum summand0_1 235 7 = piece0_1 16 := by
  decide +kernel

private theorem full0_1 : partSum summand0_1 0 242 =
    piece0_1 0 + piece0_1 1 + piece0_1 2 + piece0_1 3 + piece0_1 4 + piece0_1 5 + piece0_1 6 + piece0_1 7 + piece0_1 8 + piece0_1 9 + piece0_1 10 + piece0_1 11 + piece0_1 12 + piece0_1 13 + piece0_1 14 + piece0_1 15 + piece0_1 16 := by
  have t1 := append summand0_1 59 25 _ _ slice0_1_0 slice0_1_1
  have t2 := append summand0_1 84 19 _ _ t1 slice0_1_2
  have t3 := append summand0_1 103 16 _ _ t2 slice0_1_3
  have t4 := append summand0_1 119 14 _ _ t3 slice0_1_4
  have t5 := append summand0_1 133 12 _ _ t4 slice0_1_5
  have t6 := append summand0_1 145 11 _ _ t5 slice0_1_6
  have t7 := append summand0_1 156 11 _ _ t6 slice0_1_7
  have t8 := append summand0_1 167 10 _ _ t7 slice0_1_8
  have t9 := append summand0_1 177 9 _ _ t8 slice0_1_9
  have t10 := append summand0_1 186 9 _ _ t9 slice0_1_10
  have t11 := append summand0_1 195 9 _ _ t10 slice0_1_11
  have t12 := append summand0_1 204 8 _ _ t11 slice0_1_12
  have t13 := append summand0_1 212 8 _ _ t12 slice0_1_13
  have t14 := append summand0_1 220 8 _ _ t13 slice0_1_14
  have t15 := append summand0_1 228 7 _ _ t14 slice0_1_15
  have t16 := append summand0_1 235 7 _ _ t15 slice0_1_16
  exact t16

theorem column0_1 : checked lookup 0 ⟨1,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_1 _ full0_1 (by decide +kernel)

end Sic4.Anchor.Measure
