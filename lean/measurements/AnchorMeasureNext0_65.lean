import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_65 : Fin (Pivots.extra 0) := ⟨65,by decide +kernel⟩
private def summand0_65 := stripe lookup 0 point0_65

private def pieces0_65 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_65 u.1 u.2)

private def piece0_65 (j : ℕ) := pieces0_65.getD j 0

private theorem slice0_65_0 : partSum summand0_65 0 59 = piece0_65 0 := by
  decide +kernel

private theorem slice0_65_1 : partSum summand0_65 59 25 = piece0_65 1 := by
  decide +kernel

private theorem slice0_65_2 : partSum summand0_65 84 19 = piece0_65 2 := by
  decide +kernel

private theorem slice0_65_3 : partSum summand0_65 103 16 = piece0_65 3 := by
  decide +kernel

private theorem slice0_65_4 : partSum summand0_65 119 14 = piece0_65 4 := by
  decide +kernel

private theorem slice0_65_5 : partSum summand0_65 133 12 = piece0_65 5 := by
  decide +kernel

private theorem slice0_65_6 : partSum summand0_65 145 11 = piece0_65 6 := by
  decide +kernel

private theorem slice0_65_7 : partSum summand0_65 156 11 = piece0_65 7 := by
  decide +kernel

private theorem slice0_65_8 : partSum summand0_65 167 10 = piece0_65 8 := by
  decide +kernel

private theorem slice0_65_9 : partSum summand0_65 177 9 = piece0_65 9 := by
  decide +kernel

private theorem slice0_65_10 : partSum summand0_65 186 9 = piece0_65 10 := by
  decide +kernel

private theorem slice0_65_11 : partSum summand0_65 195 9 = piece0_65 11 := by
  decide +kernel

private theorem slice0_65_12 : partSum summand0_65 204 8 = piece0_65 12 := by
  decide +kernel

private theorem slice0_65_13 : partSum summand0_65 212 8 = piece0_65 13 := by
  decide +kernel

private theorem slice0_65_14 : partSum summand0_65 220 8 = piece0_65 14 := by
  decide +kernel

private theorem slice0_65_15 : partSum summand0_65 228 7 = piece0_65 15 := by
  decide +kernel

private theorem slice0_65_16 : partSum summand0_65 235 7 = piece0_65 16 := by
  decide +kernel

private theorem full0_65 : partSum summand0_65 0 242 =
    piece0_65 0 + piece0_65 1 + piece0_65 2 + piece0_65 3 + piece0_65 4 + piece0_65 5 + piece0_65 6 + piece0_65 7 + piece0_65 8 + piece0_65 9 + piece0_65 10 + piece0_65 11 + piece0_65 12 + piece0_65 13 + piece0_65 14 + piece0_65 15 + piece0_65 16 := by
  have t1 := append summand0_65 59 25 _ _ slice0_65_0 slice0_65_1
  have t2 := append summand0_65 84 19 _ _ t1 slice0_65_2
  have t3 := append summand0_65 103 16 _ _ t2 slice0_65_3
  have t4 := append summand0_65 119 14 _ _ t3 slice0_65_4
  have t5 := append summand0_65 133 12 _ _ t4 slice0_65_5
  have t6 := append summand0_65 145 11 _ _ t5 slice0_65_6
  have t7 := append summand0_65 156 11 _ _ t6 slice0_65_7
  have t8 := append summand0_65 167 10 _ _ t7 slice0_65_8
  have t9 := append summand0_65 177 9 _ _ t8 slice0_65_9
  have t10 := append summand0_65 186 9 _ _ t9 slice0_65_10
  have t11 := append summand0_65 195 9 _ _ t10 slice0_65_11
  have t12 := append summand0_65 204 8 _ _ t11 slice0_65_12
  have t13 := append summand0_65 212 8 _ _ t12 slice0_65_13
  have t14 := append summand0_65 220 8 _ _ t13 slice0_65_14
  have t15 := append summand0_65 228 7 _ _ t14 slice0_65_15
  have t16 := append summand0_65 235 7 _ _ t15 slice0_65_16
  exact t16

theorem column0_65 : checked lookup 0 ⟨65,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_65 _ full0_65 (by decide +kernel)

end Sic4.Anchor.Measure
