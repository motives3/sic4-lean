import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_18 : Fin (Pivots.extra 0) := ⟨18,by decide +kernel⟩
private def summand0_18 := stripe lookup 0 point0_18

private def pieces0_18 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_18 u.1 u.2)

private def piece0_18 (j : ℕ) := pieces0_18.getD j 0

private theorem slice0_18_0 : partSum summand0_18 0 59 = piece0_18 0 := by
  decide +kernel

private theorem slice0_18_1 : partSum summand0_18 59 25 = piece0_18 1 := by
  decide +kernel

private theorem slice0_18_2 : partSum summand0_18 84 19 = piece0_18 2 := by
  decide +kernel

private theorem slice0_18_3 : partSum summand0_18 103 16 = piece0_18 3 := by
  decide +kernel

private theorem slice0_18_4 : partSum summand0_18 119 14 = piece0_18 4 := by
  decide +kernel

private theorem slice0_18_5 : partSum summand0_18 133 12 = piece0_18 5 := by
  decide +kernel

private theorem slice0_18_6 : partSum summand0_18 145 11 = piece0_18 6 := by
  decide +kernel

private theorem slice0_18_7 : partSum summand0_18 156 11 = piece0_18 7 := by
  decide +kernel

private theorem slice0_18_8 : partSum summand0_18 167 10 = piece0_18 8 := by
  decide +kernel

private theorem slice0_18_9 : partSum summand0_18 177 9 = piece0_18 9 := by
  decide +kernel

private theorem slice0_18_10 : partSum summand0_18 186 9 = piece0_18 10 := by
  decide +kernel

private theorem slice0_18_11 : partSum summand0_18 195 9 = piece0_18 11 := by
  decide +kernel

private theorem slice0_18_12 : partSum summand0_18 204 8 = piece0_18 12 := by
  decide +kernel

private theorem slice0_18_13 : partSum summand0_18 212 8 = piece0_18 13 := by
  decide +kernel

private theorem slice0_18_14 : partSum summand0_18 220 8 = piece0_18 14 := by
  decide +kernel

private theorem slice0_18_15 : partSum summand0_18 228 7 = piece0_18 15 := by
  decide +kernel

private theorem slice0_18_16 : partSum summand0_18 235 7 = piece0_18 16 := by
  decide +kernel

private theorem full0_18 : partSum summand0_18 0 242 =
    piece0_18 0 + piece0_18 1 + piece0_18 2 + piece0_18 3 + piece0_18 4 + piece0_18 5 + piece0_18 6 + piece0_18 7 + piece0_18 8 + piece0_18 9 + piece0_18 10 + piece0_18 11 + piece0_18 12 + piece0_18 13 + piece0_18 14 + piece0_18 15 + piece0_18 16 := by
  have t1 := append summand0_18 59 25 _ _ slice0_18_0 slice0_18_1
  have t2 := append summand0_18 84 19 _ _ t1 slice0_18_2
  have t3 := append summand0_18 103 16 _ _ t2 slice0_18_3
  have t4 := append summand0_18 119 14 _ _ t3 slice0_18_4
  have t5 := append summand0_18 133 12 _ _ t4 slice0_18_5
  have t6 := append summand0_18 145 11 _ _ t5 slice0_18_6
  have t7 := append summand0_18 156 11 _ _ t6 slice0_18_7
  have t8 := append summand0_18 167 10 _ _ t7 slice0_18_8
  have t9 := append summand0_18 177 9 _ _ t8 slice0_18_9
  have t10 := append summand0_18 186 9 _ _ t9 slice0_18_10
  have t11 := append summand0_18 195 9 _ _ t10 slice0_18_11
  have t12 := append summand0_18 204 8 _ _ t11 slice0_18_12
  have t13 := append summand0_18 212 8 _ _ t12 slice0_18_13
  have t14 := append summand0_18 220 8 _ _ t13 slice0_18_14
  have t15 := append summand0_18 228 7 _ _ t14 slice0_18_15
  have t16 := append summand0_18 235 7 _ _ t15 slice0_18_16
  exact t16

theorem column0_18 : checked lookup 0 ⟨18,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_18 _ full0_18 (by decide +kernel)

end Sic4.Anchor.Measure
