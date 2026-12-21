import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_153 : Fin (Pivots.extra 0) := ⟨153,by decide +kernel⟩
private def summand0_153 := stripe lookup 0 point0_153

private def pieces0_153 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_153 u.1 u.2)

private def piece0_153 (j : ℕ) := pieces0_153.getD j 0

private theorem slice0_153_0 : partSum summand0_153 0 59 = piece0_153 0 := by
  decide +kernel

private theorem slice0_153_1 : partSum summand0_153 59 25 = piece0_153 1 := by
  decide +kernel

private theorem slice0_153_2 : partSum summand0_153 84 19 = piece0_153 2 := by
  decide +kernel

private theorem slice0_153_3 : partSum summand0_153 103 16 = piece0_153 3 := by
  decide +kernel

private theorem slice0_153_4 : partSum summand0_153 119 14 = piece0_153 4 := by
  decide +kernel

private theorem slice0_153_5 : partSum summand0_153 133 12 = piece0_153 5 := by
  decide +kernel

private theorem slice0_153_6 : partSum summand0_153 145 11 = piece0_153 6 := by
  decide +kernel

private theorem slice0_153_7 : partSum summand0_153 156 11 = piece0_153 7 := by
  decide +kernel

private theorem slice0_153_8 : partSum summand0_153 167 10 = piece0_153 8 := by
  decide +kernel

private theorem slice0_153_9 : partSum summand0_153 177 9 = piece0_153 9 := by
  decide +kernel

private theorem slice0_153_10 : partSum summand0_153 186 9 = piece0_153 10 := by
  decide +kernel

private theorem slice0_153_11 : partSum summand0_153 195 9 = piece0_153 11 := by
  decide +kernel

private theorem slice0_153_12 : partSum summand0_153 204 8 = piece0_153 12 := by
  decide +kernel

private theorem slice0_153_13 : partSum summand0_153 212 8 = piece0_153 13 := by
  decide +kernel

private theorem slice0_153_14 : partSum summand0_153 220 8 = piece0_153 14 := by
  decide +kernel

private theorem slice0_153_15 : partSum summand0_153 228 7 = piece0_153 15 := by
  decide +kernel

private theorem slice0_153_16 : partSum summand0_153 235 7 = piece0_153 16 := by
  decide +kernel

private theorem full0_153 : partSum summand0_153 0 242 =
    piece0_153 0 + piece0_153 1 + piece0_153 2 + piece0_153 3 + piece0_153 4 + piece0_153 5 + piece0_153 6 + piece0_153 7 + piece0_153 8 + piece0_153 9 + piece0_153 10 + piece0_153 11 + piece0_153 12 + piece0_153 13 + piece0_153 14 + piece0_153 15 + piece0_153 16 := by
  have t1 := append summand0_153 59 25 _ _ slice0_153_0 slice0_153_1
  have t2 := append summand0_153 84 19 _ _ t1 slice0_153_2
  have t3 := append summand0_153 103 16 _ _ t2 slice0_153_3
  have t4 := append summand0_153 119 14 _ _ t3 slice0_153_4
  have t5 := append summand0_153 133 12 _ _ t4 slice0_153_5
  have t6 := append summand0_153 145 11 _ _ t5 slice0_153_6
  have t7 := append summand0_153 156 11 _ _ t6 slice0_153_7
  have t8 := append summand0_153 167 10 _ _ t7 slice0_153_8
  have t9 := append summand0_153 177 9 _ _ t8 slice0_153_9
  have t10 := append summand0_153 186 9 _ _ t9 slice0_153_10
  have t11 := append summand0_153 195 9 _ _ t10 slice0_153_11
  have t12 := append summand0_153 204 8 _ _ t11 slice0_153_12
  have t13 := append summand0_153 212 8 _ _ t12 slice0_153_13
  have t14 := append summand0_153 220 8 _ _ t13 slice0_153_14
  have t15 := append summand0_153 228 7 _ _ t14 slice0_153_15
  have t16 := append summand0_153 235 7 _ _ t15 slice0_153_16
  exact t16

theorem column0_153 : checked lookup 0 ⟨153,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_153 _ full0_153 (by decide +kernel)

end Sic4.Anchor.Measure
