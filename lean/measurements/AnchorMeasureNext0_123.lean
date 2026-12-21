import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_123 : Fin (Pivots.extra 0) := ⟨123,by decide +kernel⟩
private def summand0_123 := stripe lookup 0 point0_123

private def pieces0_123 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_123 u.1 u.2)

private def piece0_123 (j : ℕ) := pieces0_123.getD j 0

private theorem slice0_123_0 : partSum summand0_123 0 59 = piece0_123 0 := by
  decide +kernel

private theorem slice0_123_1 : partSum summand0_123 59 25 = piece0_123 1 := by
  decide +kernel

private theorem slice0_123_2 : partSum summand0_123 84 19 = piece0_123 2 := by
  decide +kernel

private theorem slice0_123_3 : partSum summand0_123 103 16 = piece0_123 3 := by
  decide +kernel

private theorem slice0_123_4 : partSum summand0_123 119 14 = piece0_123 4 := by
  decide +kernel

private theorem slice0_123_5 : partSum summand0_123 133 12 = piece0_123 5 := by
  decide +kernel

private theorem slice0_123_6 : partSum summand0_123 145 11 = piece0_123 6 := by
  decide +kernel

private theorem slice0_123_7 : partSum summand0_123 156 11 = piece0_123 7 := by
  decide +kernel

private theorem slice0_123_8 : partSum summand0_123 167 10 = piece0_123 8 := by
  decide +kernel

private theorem slice0_123_9 : partSum summand0_123 177 9 = piece0_123 9 := by
  decide +kernel

private theorem slice0_123_10 : partSum summand0_123 186 9 = piece0_123 10 := by
  decide +kernel

private theorem slice0_123_11 : partSum summand0_123 195 9 = piece0_123 11 := by
  decide +kernel

private theorem slice0_123_12 : partSum summand0_123 204 8 = piece0_123 12 := by
  decide +kernel

private theorem slice0_123_13 : partSum summand0_123 212 8 = piece0_123 13 := by
  decide +kernel

private theorem slice0_123_14 : partSum summand0_123 220 8 = piece0_123 14 := by
  decide +kernel

private theorem slice0_123_15 : partSum summand0_123 228 7 = piece0_123 15 := by
  decide +kernel

private theorem slice0_123_16 : partSum summand0_123 235 7 = piece0_123 16 := by
  decide +kernel

private theorem full0_123 : partSum summand0_123 0 242 =
    piece0_123 0 + piece0_123 1 + piece0_123 2 + piece0_123 3 + piece0_123 4 + piece0_123 5 + piece0_123 6 + piece0_123 7 + piece0_123 8 + piece0_123 9 + piece0_123 10 + piece0_123 11 + piece0_123 12 + piece0_123 13 + piece0_123 14 + piece0_123 15 + piece0_123 16 := by
  have t1 := append summand0_123 59 25 _ _ slice0_123_0 slice0_123_1
  have t2 := append summand0_123 84 19 _ _ t1 slice0_123_2
  have t3 := append summand0_123 103 16 _ _ t2 slice0_123_3
  have t4 := append summand0_123 119 14 _ _ t3 slice0_123_4
  have t5 := append summand0_123 133 12 _ _ t4 slice0_123_5
  have t6 := append summand0_123 145 11 _ _ t5 slice0_123_6
  have t7 := append summand0_123 156 11 _ _ t6 slice0_123_7
  have t8 := append summand0_123 167 10 _ _ t7 slice0_123_8
  have t9 := append summand0_123 177 9 _ _ t8 slice0_123_9
  have t10 := append summand0_123 186 9 _ _ t9 slice0_123_10
  have t11 := append summand0_123 195 9 _ _ t10 slice0_123_11
  have t12 := append summand0_123 204 8 _ _ t11 slice0_123_12
  have t13 := append summand0_123 212 8 _ _ t12 slice0_123_13
  have t14 := append summand0_123 220 8 _ _ t13 slice0_123_14
  have t15 := append summand0_123 228 7 _ _ t14 slice0_123_15
  have t16 := append summand0_123 235 7 _ _ t15 slice0_123_16
  exact t16

theorem column0_123 : checked lookup 0 ⟨123,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_123 _ full0_123 (by decide +kernel)

end Sic4.Anchor.Measure
