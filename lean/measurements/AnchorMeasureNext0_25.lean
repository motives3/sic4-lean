import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_25 : Fin (Pivots.extra 0) := ⟨25,by decide +kernel⟩
private def summand0_25 := stripe lookup 0 point0_25

private def pieces0_25 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_25 u.1 u.2)

private def piece0_25 (j : ℕ) := pieces0_25.getD j 0

private theorem slice0_25_0 : partSum summand0_25 0 59 = piece0_25 0 := by
  decide +kernel

private theorem slice0_25_1 : partSum summand0_25 59 25 = piece0_25 1 := by
  decide +kernel

private theorem slice0_25_2 : partSum summand0_25 84 19 = piece0_25 2 := by
  decide +kernel

private theorem slice0_25_3 : partSum summand0_25 103 16 = piece0_25 3 := by
  decide +kernel

private theorem slice0_25_4 : partSum summand0_25 119 14 = piece0_25 4 := by
  decide +kernel

private theorem slice0_25_5 : partSum summand0_25 133 12 = piece0_25 5 := by
  decide +kernel

private theorem slice0_25_6 : partSum summand0_25 145 11 = piece0_25 6 := by
  decide +kernel

private theorem slice0_25_7 : partSum summand0_25 156 11 = piece0_25 7 := by
  decide +kernel

private theorem slice0_25_8 : partSum summand0_25 167 10 = piece0_25 8 := by
  decide +kernel

private theorem slice0_25_9 : partSum summand0_25 177 9 = piece0_25 9 := by
  decide +kernel

private theorem slice0_25_10 : partSum summand0_25 186 9 = piece0_25 10 := by
  decide +kernel

private theorem slice0_25_11 : partSum summand0_25 195 9 = piece0_25 11 := by
  decide +kernel

private theorem slice0_25_12 : partSum summand0_25 204 8 = piece0_25 12 := by
  decide +kernel

private theorem slice0_25_13 : partSum summand0_25 212 8 = piece0_25 13 := by
  decide +kernel

private theorem slice0_25_14 : partSum summand0_25 220 8 = piece0_25 14 := by
  decide +kernel

private theorem slice0_25_15 : partSum summand0_25 228 7 = piece0_25 15 := by
  decide +kernel

private theorem slice0_25_16 : partSum summand0_25 235 7 = piece0_25 16 := by
  decide +kernel

private theorem full0_25 : partSum summand0_25 0 242 =
    piece0_25 0 + piece0_25 1 + piece0_25 2 + piece0_25 3 + piece0_25 4 + piece0_25 5 + piece0_25 6 + piece0_25 7 + piece0_25 8 + piece0_25 9 + piece0_25 10 + piece0_25 11 + piece0_25 12 + piece0_25 13 + piece0_25 14 + piece0_25 15 + piece0_25 16 := by
  have t1 := append summand0_25 59 25 _ _ slice0_25_0 slice0_25_1
  have t2 := append summand0_25 84 19 _ _ t1 slice0_25_2
  have t3 := append summand0_25 103 16 _ _ t2 slice0_25_3
  have t4 := append summand0_25 119 14 _ _ t3 slice0_25_4
  have t5 := append summand0_25 133 12 _ _ t4 slice0_25_5
  have t6 := append summand0_25 145 11 _ _ t5 slice0_25_6
  have t7 := append summand0_25 156 11 _ _ t6 slice0_25_7
  have t8 := append summand0_25 167 10 _ _ t7 slice0_25_8
  have t9 := append summand0_25 177 9 _ _ t8 slice0_25_9
  have t10 := append summand0_25 186 9 _ _ t9 slice0_25_10
  have t11 := append summand0_25 195 9 _ _ t10 slice0_25_11
  have t12 := append summand0_25 204 8 _ _ t11 slice0_25_12
  have t13 := append summand0_25 212 8 _ _ t12 slice0_25_13
  have t14 := append summand0_25 220 8 _ _ t13 slice0_25_14
  have t15 := append summand0_25 228 7 _ _ t14 slice0_25_15
  have t16 := append summand0_25 235 7 _ _ t15 slice0_25_16
  exact t16

theorem column0_25 : checked lookup 0 ⟨25,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_25 _ full0_25 (by decide +kernel)

end Sic4.Anchor.Measure
