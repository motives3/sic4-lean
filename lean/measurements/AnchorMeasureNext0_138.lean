import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_138 : Fin (Pivots.extra 0) := ⟨138,by decide +kernel⟩
private def summand0_138 := stripe lookup 0 point0_138

private def pieces0_138 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_138 u.1 u.2)

private def piece0_138 (j : ℕ) := pieces0_138.getD j 0

private theorem slice0_138_0 : partSum summand0_138 0 59 = piece0_138 0 := by
  decide +kernel

private theorem slice0_138_1 : partSum summand0_138 59 25 = piece0_138 1 := by
  decide +kernel

private theorem slice0_138_2 : partSum summand0_138 84 19 = piece0_138 2 := by
  decide +kernel

private theorem slice0_138_3 : partSum summand0_138 103 16 = piece0_138 3 := by
  decide +kernel

private theorem slice0_138_4 : partSum summand0_138 119 14 = piece0_138 4 := by
  decide +kernel

private theorem slice0_138_5 : partSum summand0_138 133 12 = piece0_138 5 := by
  decide +kernel

private theorem slice0_138_6 : partSum summand0_138 145 11 = piece0_138 6 := by
  decide +kernel

private theorem slice0_138_7 : partSum summand0_138 156 11 = piece0_138 7 := by
  decide +kernel

private theorem slice0_138_8 : partSum summand0_138 167 10 = piece0_138 8 := by
  decide +kernel

private theorem slice0_138_9 : partSum summand0_138 177 9 = piece0_138 9 := by
  decide +kernel

private theorem slice0_138_10 : partSum summand0_138 186 9 = piece0_138 10 := by
  decide +kernel

private theorem slice0_138_11 : partSum summand0_138 195 9 = piece0_138 11 := by
  decide +kernel

private theorem slice0_138_12 : partSum summand0_138 204 8 = piece0_138 12 := by
  decide +kernel

private theorem slice0_138_13 : partSum summand0_138 212 8 = piece0_138 13 := by
  decide +kernel

private theorem slice0_138_14 : partSum summand0_138 220 8 = piece0_138 14 := by
  decide +kernel

private theorem slice0_138_15 : partSum summand0_138 228 7 = piece0_138 15 := by
  decide +kernel

private theorem slice0_138_16 : partSum summand0_138 235 7 = piece0_138 16 := by
  decide +kernel

private theorem full0_138 : partSum summand0_138 0 242 =
    piece0_138 0 + piece0_138 1 + piece0_138 2 + piece0_138 3 + piece0_138 4 + piece0_138 5 + piece0_138 6 + piece0_138 7 + piece0_138 8 + piece0_138 9 + piece0_138 10 + piece0_138 11 + piece0_138 12 + piece0_138 13 + piece0_138 14 + piece0_138 15 + piece0_138 16 := by
  have t1 := append summand0_138 59 25 _ _ slice0_138_0 slice0_138_1
  have t2 := append summand0_138 84 19 _ _ t1 slice0_138_2
  have t3 := append summand0_138 103 16 _ _ t2 slice0_138_3
  have t4 := append summand0_138 119 14 _ _ t3 slice0_138_4
  have t5 := append summand0_138 133 12 _ _ t4 slice0_138_5
  have t6 := append summand0_138 145 11 _ _ t5 slice0_138_6
  have t7 := append summand0_138 156 11 _ _ t6 slice0_138_7
  have t8 := append summand0_138 167 10 _ _ t7 slice0_138_8
  have t9 := append summand0_138 177 9 _ _ t8 slice0_138_9
  have t10 := append summand0_138 186 9 _ _ t9 slice0_138_10
  have t11 := append summand0_138 195 9 _ _ t10 slice0_138_11
  have t12 := append summand0_138 204 8 _ _ t11 slice0_138_12
  have t13 := append summand0_138 212 8 _ _ t12 slice0_138_13
  have t14 := append summand0_138 220 8 _ _ t13 slice0_138_14
  have t15 := append summand0_138 228 7 _ _ t14 slice0_138_15
  have t16 := append summand0_138 235 7 _ _ t15 slice0_138_16
  exact t16

theorem column0_138 : checked lookup 0 ⟨138,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_138 _ full0_138 (by decide +kernel)

end Sic4.Anchor.Measure
