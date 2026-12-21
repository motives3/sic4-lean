import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_15 : Fin (Pivots.extra 0) := ⟨15,by decide +kernel⟩
private def summand0_15 := stripe lookup 0 point0_15

private def pieces0_15 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_15 u.1 u.2)

private def piece0_15 (j : ℕ) := pieces0_15.getD j 0

private theorem slice0_15_0 : partSum summand0_15 0 59 = piece0_15 0 := by
  decide +kernel

private theorem slice0_15_1 : partSum summand0_15 59 25 = piece0_15 1 := by
  decide +kernel

private theorem slice0_15_2 : partSum summand0_15 84 19 = piece0_15 2 := by
  decide +kernel

private theorem slice0_15_3 : partSum summand0_15 103 16 = piece0_15 3 := by
  decide +kernel

private theorem slice0_15_4 : partSum summand0_15 119 14 = piece0_15 4 := by
  decide +kernel

private theorem slice0_15_5 : partSum summand0_15 133 12 = piece0_15 5 := by
  decide +kernel

private theorem slice0_15_6 : partSum summand0_15 145 11 = piece0_15 6 := by
  decide +kernel

private theorem slice0_15_7 : partSum summand0_15 156 11 = piece0_15 7 := by
  decide +kernel

private theorem slice0_15_8 : partSum summand0_15 167 10 = piece0_15 8 := by
  decide +kernel

private theorem slice0_15_9 : partSum summand0_15 177 9 = piece0_15 9 := by
  decide +kernel

private theorem slice0_15_10 : partSum summand0_15 186 9 = piece0_15 10 := by
  decide +kernel

private theorem slice0_15_11 : partSum summand0_15 195 9 = piece0_15 11 := by
  decide +kernel

private theorem slice0_15_12 : partSum summand0_15 204 8 = piece0_15 12 := by
  decide +kernel

private theorem slice0_15_13 : partSum summand0_15 212 8 = piece0_15 13 := by
  decide +kernel

private theorem slice0_15_14 : partSum summand0_15 220 8 = piece0_15 14 := by
  decide +kernel

private theorem slice0_15_15 : partSum summand0_15 228 7 = piece0_15 15 := by
  decide +kernel

private theorem slice0_15_16 : partSum summand0_15 235 7 = piece0_15 16 := by
  decide +kernel

private theorem full0_15 : partSum summand0_15 0 242 =
    piece0_15 0 + piece0_15 1 + piece0_15 2 + piece0_15 3 + piece0_15 4 + piece0_15 5 + piece0_15 6 + piece0_15 7 + piece0_15 8 + piece0_15 9 + piece0_15 10 + piece0_15 11 + piece0_15 12 + piece0_15 13 + piece0_15 14 + piece0_15 15 + piece0_15 16 := by
  have t1 := append summand0_15 59 25 _ _ slice0_15_0 slice0_15_1
  have t2 := append summand0_15 84 19 _ _ t1 slice0_15_2
  have t3 := append summand0_15 103 16 _ _ t2 slice0_15_3
  have t4 := append summand0_15 119 14 _ _ t3 slice0_15_4
  have t5 := append summand0_15 133 12 _ _ t4 slice0_15_5
  have t6 := append summand0_15 145 11 _ _ t5 slice0_15_6
  have t7 := append summand0_15 156 11 _ _ t6 slice0_15_7
  have t8 := append summand0_15 167 10 _ _ t7 slice0_15_8
  have t9 := append summand0_15 177 9 _ _ t8 slice0_15_9
  have t10 := append summand0_15 186 9 _ _ t9 slice0_15_10
  have t11 := append summand0_15 195 9 _ _ t10 slice0_15_11
  have t12 := append summand0_15 204 8 _ _ t11 slice0_15_12
  have t13 := append summand0_15 212 8 _ _ t12 slice0_15_13
  have t14 := append summand0_15 220 8 _ _ t13 slice0_15_14
  have t15 := append summand0_15 228 7 _ _ t14 slice0_15_15
  have t16 := append summand0_15 235 7 _ _ t15 slice0_15_16
  exact t16

theorem column0_15 : checked lookup 0 ⟨15,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_15 _ full0_15 (by decide +kernel)

end Sic4.Anchor.Measure
