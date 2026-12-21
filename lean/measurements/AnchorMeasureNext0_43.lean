import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_43 : Fin (Pivots.extra 0) := ⟨43,by decide +kernel⟩
private def summand0_43 := stripe lookup 0 point0_43

private def pieces0_43 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_43 u.1 u.2)

private def piece0_43 (j : ℕ) := pieces0_43.getD j 0

private theorem slice0_43_0 : partSum summand0_43 0 59 = piece0_43 0 := by
  decide +kernel

private theorem slice0_43_1 : partSum summand0_43 59 25 = piece0_43 1 := by
  decide +kernel

private theorem slice0_43_2 : partSum summand0_43 84 19 = piece0_43 2 := by
  decide +kernel

private theorem slice0_43_3 : partSum summand0_43 103 16 = piece0_43 3 := by
  decide +kernel

private theorem slice0_43_4 : partSum summand0_43 119 14 = piece0_43 4 := by
  decide +kernel

private theorem slice0_43_5 : partSum summand0_43 133 12 = piece0_43 5 := by
  decide +kernel

private theorem slice0_43_6 : partSum summand0_43 145 11 = piece0_43 6 := by
  decide +kernel

private theorem slice0_43_7 : partSum summand0_43 156 11 = piece0_43 7 := by
  decide +kernel

private theorem slice0_43_8 : partSum summand0_43 167 10 = piece0_43 8 := by
  decide +kernel

private theorem slice0_43_9 : partSum summand0_43 177 9 = piece0_43 9 := by
  decide +kernel

private theorem slice0_43_10 : partSum summand0_43 186 9 = piece0_43 10 := by
  decide +kernel

private theorem slice0_43_11 : partSum summand0_43 195 9 = piece0_43 11 := by
  decide +kernel

private theorem slice0_43_12 : partSum summand0_43 204 8 = piece0_43 12 := by
  decide +kernel

private theorem slice0_43_13 : partSum summand0_43 212 8 = piece0_43 13 := by
  decide +kernel

private theorem slice0_43_14 : partSum summand0_43 220 8 = piece0_43 14 := by
  decide +kernel

private theorem slice0_43_15 : partSum summand0_43 228 7 = piece0_43 15 := by
  decide +kernel

private theorem slice0_43_16 : partSum summand0_43 235 7 = piece0_43 16 := by
  decide +kernel

private theorem full0_43 : partSum summand0_43 0 242 =
    piece0_43 0 + piece0_43 1 + piece0_43 2 + piece0_43 3 + piece0_43 4 + piece0_43 5 + piece0_43 6 + piece0_43 7 + piece0_43 8 + piece0_43 9 + piece0_43 10 + piece0_43 11 + piece0_43 12 + piece0_43 13 + piece0_43 14 + piece0_43 15 + piece0_43 16 := by
  have t1 := append summand0_43 59 25 _ _ slice0_43_0 slice0_43_1
  have t2 := append summand0_43 84 19 _ _ t1 slice0_43_2
  have t3 := append summand0_43 103 16 _ _ t2 slice0_43_3
  have t4 := append summand0_43 119 14 _ _ t3 slice0_43_4
  have t5 := append summand0_43 133 12 _ _ t4 slice0_43_5
  have t6 := append summand0_43 145 11 _ _ t5 slice0_43_6
  have t7 := append summand0_43 156 11 _ _ t6 slice0_43_7
  have t8 := append summand0_43 167 10 _ _ t7 slice0_43_8
  have t9 := append summand0_43 177 9 _ _ t8 slice0_43_9
  have t10 := append summand0_43 186 9 _ _ t9 slice0_43_10
  have t11 := append summand0_43 195 9 _ _ t10 slice0_43_11
  have t12 := append summand0_43 204 8 _ _ t11 slice0_43_12
  have t13 := append summand0_43 212 8 _ _ t12 slice0_43_13
  have t14 := append summand0_43 220 8 _ _ t13 slice0_43_14
  have t15 := append summand0_43 228 7 _ _ t14 slice0_43_15
  have t16 := append summand0_43 235 7 _ _ t15 slice0_43_16
  exact t16

theorem column0_43 : checked lookup 0 ⟨43,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_43 _ full0_43 (by decide +kernel)

end Sic4.Anchor.Measure
