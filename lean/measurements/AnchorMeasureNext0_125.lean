import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_125 : Fin (Pivots.extra 0) := ⟨125,by decide +kernel⟩
private def summand0_125 := stripe lookup 0 point0_125

private def pieces0_125 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_125 u.1 u.2)

private def piece0_125 (j : ℕ) := pieces0_125.getD j 0

private theorem slice0_125_0 : partSum summand0_125 0 59 = piece0_125 0 := by
  decide +kernel

private theorem slice0_125_1 : partSum summand0_125 59 25 = piece0_125 1 := by
  decide +kernel

private theorem slice0_125_2 : partSum summand0_125 84 19 = piece0_125 2 := by
  decide +kernel

private theorem slice0_125_3 : partSum summand0_125 103 16 = piece0_125 3 := by
  decide +kernel

private theorem slice0_125_4 : partSum summand0_125 119 14 = piece0_125 4 := by
  decide +kernel

private theorem slice0_125_5 : partSum summand0_125 133 12 = piece0_125 5 := by
  decide +kernel

private theorem slice0_125_6 : partSum summand0_125 145 11 = piece0_125 6 := by
  decide +kernel

private theorem slice0_125_7 : partSum summand0_125 156 11 = piece0_125 7 := by
  decide +kernel

private theorem slice0_125_8 : partSum summand0_125 167 10 = piece0_125 8 := by
  decide +kernel

private theorem slice0_125_9 : partSum summand0_125 177 9 = piece0_125 9 := by
  decide +kernel

private theorem slice0_125_10 : partSum summand0_125 186 9 = piece0_125 10 := by
  decide +kernel

private theorem slice0_125_11 : partSum summand0_125 195 9 = piece0_125 11 := by
  decide +kernel

private theorem slice0_125_12 : partSum summand0_125 204 8 = piece0_125 12 := by
  decide +kernel

private theorem slice0_125_13 : partSum summand0_125 212 8 = piece0_125 13 := by
  decide +kernel

private theorem slice0_125_14 : partSum summand0_125 220 8 = piece0_125 14 := by
  decide +kernel

private theorem slice0_125_15 : partSum summand0_125 228 7 = piece0_125 15 := by
  decide +kernel

private theorem slice0_125_16 : partSum summand0_125 235 7 = piece0_125 16 := by
  decide +kernel

private theorem full0_125 : partSum summand0_125 0 242 =
    piece0_125 0 + piece0_125 1 + piece0_125 2 + piece0_125 3 + piece0_125 4 + piece0_125 5 + piece0_125 6 + piece0_125 7 + piece0_125 8 + piece0_125 9 + piece0_125 10 + piece0_125 11 + piece0_125 12 + piece0_125 13 + piece0_125 14 + piece0_125 15 + piece0_125 16 := by
  have t1 := append summand0_125 59 25 _ _ slice0_125_0 slice0_125_1
  have t2 := append summand0_125 84 19 _ _ t1 slice0_125_2
  have t3 := append summand0_125 103 16 _ _ t2 slice0_125_3
  have t4 := append summand0_125 119 14 _ _ t3 slice0_125_4
  have t5 := append summand0_125 133 12 _ _ t4 slice0_125_5
  have t6 := append summand0_125 145 11 _ _ t5 slice0_125_6
  have t7 := append summand0_125 156 11 _ _ t6 slice0_125_7
  have t8 := append summand0_125 167 10 _ _ t7 slice0_125_8
  have t9 := append summand0_125 177 9 _ _ t8 slice0_125_9
  have t10 := append summand0_125 186 9 _ _ t9 slice0_125_10
  have t11 := append summand0_125 195 9 _ _ t10 slice0_125_11
  have t12 := append summand0_125 204 8 _ _ t11 slice0_125_12
  have t13 := append summand0_125 212 8 _ _ t12 slice0_125_13
  have t14 := append summand0_125 220 8 _ _ t13 slice0_125_14
  have t15 := append summand0_125 228 7 _ _ t14 slice0_125_15
  have t16 := append summand0_125 235 7 _ _ t15 slice0_125_16
  exact t16

theorem column0_125 : checked lookup 0 ⟨125,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_125 _ full0_125 (by decide +kernel)

end Sic4.Anchor.Measure
