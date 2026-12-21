import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_142 : Fin (Pivots.extra 0) := ⟨142,by decide +kernel⟩
private def summand0_142 := stripe lookup 0 point0_142

private def pieces0_142 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_142 u.1 u.2)

private def piece0_142 (j : ℕ) := pieces0_142.getD j 0

private theorem slice0_142_0 : partSum summand0_142 0 59 = piece0_142 0 := by
  decide +kernel

private theorem slice0_142_1 : partSum summand0_142 59 25 = piece0_142 1 := by
  decide +kernel

private theorem slice0_142_2 : partSum summand0_142 84 19 = piece0_142 2 := by
  decide +kernel

private theorem slice0_142_3 : partSum summand0_142 103 16 = piece0_142 3 := by
  decide +kernel

private theorem slice0_142_4 : partSum summand0_142 119 14 = piece0_142 4 := by
  decide +kernel

private theorem slice0_142_5 : partSum summand0_142 133 12 = piece0_142 5 := by
  decide +kernel

private theorem slice0_142_6 : partSum summand0_142 145 11 = piece0_142 6 := by
  decide +kernel

private theorem slice0_142_7 : partSum summand0_142 156 11 = piece0_142 7 := by
  decide +kernel

private theorem slice0_142_8 : partSum summand0_142 167 10 = piece0_142 8 := by
  decide +kernel

private theorem slice0_142_9 : partSum summand0_142 177 9 = piece0_142 9 := by
  decide +kernel

private theorem slice0_142_10 : partSum summand0_142 186 9 = piece0_142 10 := by
  decide +kernel

private theorem slice0_142_11 : partSum summand0_142 195 9 = piece0_142 11 := by
  decide +kernel

private theorem slice0_142_12 : partSum summand0_142 204 8 = piece0_142 12 := by
  decide +kernel

private theorem slice0_142_13 : partSum summand0_142 212 8 = piece0_142 13 := by
  decide +kernel

private theorem slice0_142_14 : partSum summand0_142 220 8 = piece0_142 14 := by
  decide +kernel

private theorem slice0_142_15 : partSum summand0_142 228 7 = piece0_142 15 := by
  decide +kernel

private theorem slice0_142_16 : partSum summand0_142 235 7 = piece0_142 16 := by
  decide +kernel

private theorem full0_142 : partSum summand0_142 0 242 =
    piece0_142 0 + piece0_142 1 + piece0_142 2 + piece0_142 3 + piece0_142 4 + piece0_142 5 + piece0_142 6 + piece0_142 7 + piece0_142 8 + piece0_142 9 + piece0_142 10 + piece0_142 11 + piece0_142 12 + piece0_142 13 + piece0_142 14 + piece0_142 15 + piece0_142 16 := by
  have t1 := append summand0_142 59 25 _ _ slice0_142_0 slice0_142_1
  have t2 := append summand0_142 84 19 _ _ t1 slice0_142_2
  have t3 := append summand0_142 103 16 _ _ t2 slice0_142_3
  have t4 := append summand0_142 119 14 _ _ t3 slice0_142_4
  have t5 := append summand0_142 133 12 _ _ t4 slice0_142_5
  have t6 := append summand0_142 145 11 _ _ t5 slice0_142_6
  have t7 := append summand0_142 156 11 _ _ t6 slice0_142_7
  have t8 := append summand0_142 167 10 _ _ t7 slice0_142_8
  have t9 := append summand0_142 177 9 _ _ t8 slice0_142_9
  have t10 := append summand0_142 186 9 _ _ t9 slice0_142_10
  have t11 := append summand0_142 195 9 _ _ t10 slice0_142_11
  have t12 := append summand0_142 204 8 _ _ t11 slice0_142_12
  have t13 := append summand0_142 212 8 _ _ t12 slice0_142_13
  have t14 := append summand0_142 220 8 _ _ t13 slice0_142_14
  have t15 := append summand0_142 228 7 _ _ t14 slice0_142_15
  have t16 := append summand0_142 235 7 _ _ t15 slice0_142_16
  exact t16

theorem column0_142 : checked lookup 0 ⟨142,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_142 _ full0_142 (by decide +kernel)

end Sic4.Anchor.Measure
