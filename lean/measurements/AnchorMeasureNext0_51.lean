import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_51 : Fin (Pivots.extra 0) := ⟨51,by decide +kernel⟩
private def summand0_51 := stripe lookup 0 point0_51

private def pieces0_51 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_51 u.1 u.2)

private def piece0_51 (j : ℕ) := pieces0_51.getD j 0

private theorem slice0_51_0 : partSum summand0_51 0 59 = piece0_51 0 := by
  decide +kernel

private theorem slice0_51_1 : partSum summand0_51 59 25 = piece0_51 1 := by
  decide +kernel

private theorem slice0_51_2 : partSum summand0_51 84 19 = piece0_51 2 := by
  decide +kernel

private theorem slice0_51_3 : partSum summand0_51 103 16 = piece0_51 3 := by
  decide +kernel

private theorem slice0_51_4 : partSum summand0_51 119 14 = piece0_51 4 := by
  decide +kernel

private theorem slice0_51_5 : partSum summand0_51 133 12 = piece0_51 5 := by
  decide +kernel

private theorem slice0_51_6 : partSum summand0_51 145 11 = piece0_51 6 := by
  decide +kernel

private theorem slice0_51_7 : partSum summand0_51 156 11 = piece0_51 7 := by
  decide +kernel

private theorem slice0_51_8 : partSum summand0_51 167 10 = piece0_51 8 := by
  decide +kernel

private theorem slice0_51_9 : partSum summand0_51 177 9 = piece0_51 9 := by
  decide +kernel

private theorem slice0_51_10 : partSum summand0_51 186 9 = piece0_51 10 := by
  decide +kernel

private theorem slice0_51_11 : partSum summand0_51 195 9 = piece0_51 11 := by
  decide +kernel

private theorem slice0_51_12 : partSum summand0_51 204 8 = piece0_51 12 := by
  decide +kernel

private theorem slice0_51_13 : partSum summand0_51 212 8 = piece0_51 13 := by
  decide +kernel

private theorem slice0_51_14 : partSum summand0_51 220 8 = piece0_51 14 := by
  decide +kernel

private theorem slice0_51_15 : partSum summand0_51 228 7 = piece0_51 15 := by
  decide +kernel

private theorem slice0_51_16 : partSum summand0_51 235 7 = piece0_51 16 := by
  decide +kernel

private theorem full0_51 : partSum summand0_51 0 242 =
    piece0_51 0 + piece0_51 1 + piece0_51 2 + piece0_51 3 + piece0_51 4 + piece0_51 5 + piece0_51 6 + piece0_51 7 + piece0_51 8 + piece0_51 9 + piece0_51 10 + piece0_51 11 + piece0_51 12 + piece0_51 13 + piece0_51 14 + piece0_51 15 + piece0_51 16 := by
  have t1 := append summand0_51 59 25 _ _ slice0_51_0 slice0_51_1
  have t2 := append summand0_51 84 19 _ _ t1 slice0_51_2
  have t3 := append summand0_51 103 16 _ _ t2 slice0_51_3
  have t4 := append summand0_51 119 14 _ _ t3 slice0_51_4
  have t5 := append summand0_51 133 12 _ _ t4 slice0_51_5
  have t6 := append summand0_51 145 11 _ _ t5 slice0_51_6
  have t7 := append summand0_51 156 11 _ _ t6 slice0_51_7
  have t8 := append summand0_51 167 10 _ _ t7 slice0_51_8
  have t9 := append summand0_51 177 9 _ _ t8 slice0_51_9
  have t10 := append summand0_51 186 9 _ _ t9 slice0_51_10
  have t11 := append summand0_51 195 9 _ _ t10 slice0_51_11
  have t12 := append summand0_51 204 8 _ _ t11 slice0_51_12
  have t13 := append summand0_51 212 8 _ _ t12 slice0_51_13
  have t14 := append summand0_51 220 8 _ _ t13 slice0_51_14
  have t15 := append summand0_51 228 7 _ _ t14 slice0_51_15
  have t16 := append summand0_51 235 7 _ _ t15 slice0_51_16
  exact t16

theorem column0_51 : checked lookup 0 ⟨51,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_51 _ full0_51 (by decide +kernel)

end Sic4.Anchor.Measure
