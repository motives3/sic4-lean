import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_74 : Fin (Pivots.extra 0) := ⟨74,by decide +kernel⟩
private def summand0_74 := stripe lookup 0 point0_74

private def pieces0_74 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_74 u.1 u.2)

private def piece0_74 (j : ℕ) := pieces0_74.getD j 0

private theorem slice0_74_0 : partSum summand0_74 0 59 = piece0_74 0 := by
  decide +kernel

private theorem slice0_74_1 : partSum summand0_74 59 25 = piece0_74 1 := by
  decide +kernel

private theorem slice0_74_2 : partSum summand0_74 84 19 = piece0_74 2 := by
  decide +kernel

private theorem slice0_74_3 : partSum summand0_74 103 16 = piece0_74 3 := by
  decide +kernel

private theorem slice0_74_4 : partSum summand0_74 119 14 = piece0_74 4 := by
  decide +kernel

private theorem slice0_74_5 : partSum summand0_74 133 12 = piece0_74 5 := by
  decide +kernel

private theorem slice0_74_6 : partSum summand0_74 145 11 = piece0_74 6 := by
  decide +kernel

private theorem slice0_74_7 : partSum summand0_74 156 11 = piece0_74 7 := by
  decide +kernel

private theorem slice0_74_8 : partSum summand0_74 167 10 = piece0_74 8 := by
  decide +kernel

private theorem slice0_74_9 : partSum summand0_74 177 9 = piece0_74 9 := by
  decide +kernel

private theorem slice0_74_10 : partSum summand0_74 186 9 = piece0_74 10 := by
  decide +kernel

private theorem slice0_74_11 : partSum summand0_74 195 9 = piece0_74 11 := by
  decide +kernel

private theorem slice0_74_12 : partSum summand0_74 204 8 = piece0_74 12 := by
  decide +kernel

private theorem slice0_74_13 : partSum summand0_74 212 8 = piece0_74 13 := by
  decide +kernel

private theorem slice0_74_14 : partSum summand0_74 220 8 = piece0_74 14 := by
  decide +kernel

private theorem slice0_74_15 : partSum summand0_74 228 7 = piece0_74 15 := by
  decide +kernel

private theorem slice0_74_16 : partSum summand0_74 235 7 = piece0_74 16 := by
  decide +kernel

private theorem full0_74 : partSum summand0_74 0 242 =
    piece0_74 0 + piece0_74 1 + piece0_74 2 + piece0_74 3 + piece0_74 4 + piece0_74 5 + piece0_74 6 + piece0_74 7 + piece0_74 8 + piece0_74 9 + piece0_74 10 + piece0_74 11 + piece0_74 12 + piece0_74 13 + piece0_74 14 + piece0_74 15 + piece0_74 16 := by
  have t1 := append summand0_74 59 25 _ _ slice0_74_0 slice0_74_1
  have t2 := append summand0_74 84 19 _ _ t1 slice0_74_2
  have t3 := append summand0_74 103 16 _ _ t2 slice0_74_3
  have t4 := append summand0_74 119 14 _ _ t3 slice0_74_4
  have t5 := append summand0_74 133 12 _ _ t4 slice0_74_5
  have t6 := append summand0_74 145 11 _ _ t5 slice0_74_6
  have t7 := append summand0_74 156 11 _ _ t6 slice0_74_7
  have t8 := append summand0_74 167 10 _ _ t7 slice0_74_8
  have t9 := append summand0_74 177 9 _ _ t8 slice0_74_9
  have t10 := append summand0_74 186 9 _ _ t9 slice0_74_10
  have t11 := append summand0_74 195 9 _ _ t10 slice0_74_11
  have t12 := append summand0_74 204 8 _ _ t11 slice0_74_12
  have t13 := append summand0_74 212 8 _ _ t12 slice0_74_13
  have t14 := append summand0_74 220 8 _ _ t13 slice0_74_14
  have t15 := append summand0_74 228 7 _ _ t14 slice0_74_15
  have t16 := append summand0_74 235 7 _ _ t15 slice0_74_16
  exact t16

theorem column0_74 : checked lookup 0 ⟨74,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_74 _ full0_74 (by decide +kernel)

end Sic4.Anchor.Measure
