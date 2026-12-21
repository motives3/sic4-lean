import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_155 : Fin (Pivots.extra 0) := ⟨155,by decide +kernel⟩
private def summand0_155 := stripe lookup 0 point0_155

private def pieces0_155 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_155 u.1 u.2)

private def piece0_155 (j : ℕ) := pieces0_155.getD j 0

private theorem slice0_155_0 : partSum summand0_155 0 59 = piece0_155 0 := by
  decide +kernel

private theorem slice0_155_1 : partSum summand0_155 59 25 = piece0_155 1 := by
  decide +kernel

private theorem slice0_155_2 : partSum summand0_155 84 19 = piece0_155 2 := by
  decide +kernel

private theorem slice0_155_3 : partSum summand0_155 103 16 = piece0_155 3 := by
  decide +kernel

private theorem slice0_155_4 : partSum summand0_155 119 14 = piece0_155 4 := by
  decide +kernel

private theorem slice0_155_5 : partSum summand0_155 133 12 = piece0_155 5 := by
  decide +kernel

private theorem slice0_155_6 : partSum summand0_155 145 11 = piece0_155 6 := by
  decide +kernel

private theorem slice0_155_7 : partSum summand0_155 156 11 = piece0_155 7 := by
  decide +kernel

private theorem slice0_155_8 : partSum summand0_155 167 10 = piece0_155 8 := by
  decide +kernel

private theorem slice0_155_9 : partSum summand0_155 177 9 = piece0_155 9 := by
  decide +kernel

private theorem slice0_155_10 : partSum summand0_155 186 9 = piece0_155 10 := by
  decide +kernel

private theorem slice0_155_11 : partSum summand0_155 195 9 = piece0_155 11 := by
  decide +kernel

private theorem slice0_155_12 : partSum summand0_155 204 8 = piece0_155 12 := by
  decide +kernel

private theorem slice0_155_13 : partSum summand0_155 212 8 = piece0_155 13 := by
  decide +kernel

private theorem slice0_155_14 : partSum summand0_155 220 8 = piece0_155 14 := by
  decide +kernel

private theorem slice0_155_15 : partSum summand0_155 228 7 = piece0_155 15 := by
  decide +kernel

private theorem slice0_155_16 : partSum summand0_155 235 7 = piece0_155 16 := by
  decide +kernel

private theorem full0_155 : partSum summand0_155 0 242 =
    piece0_155 0 + piece0_155 1 + piece0_155 2 + piece0_155 3 + piece0_155 4 + piece0_155 5 + piece0_155 6 + piece0_155 7 + piece0_155 8 + piece0_155 9 + piece0_155 10 + piece0_155 11 + piece0_155 12 + piece0_155 13 + piece0_155 14 + piece0_155 15 + piece0_155 16 := by
  have t1 := append summand0_155 59 25 _ _ slice0_155_0 slice0_155_1
  have t2 := append summand0_155 84 19 _ _ t1 slice0_155_2
  have t3 := append summand0_155 103 16 _ _ t2 slice0_155_3
  have t4 := append summand0_155 119 14 _ _ t3 slice0_155_4
  have t5 := append summand0_155 133 12 _ _ t4 slice0_155_5
  have t6 := append summand0_155 145 11 _ _ t5 slice0_155_6
  have t7 := append summand0_155 156 11 _ _ t6 slice0_155_7
  have t8 := append summand0_155 167 10 _ _ t7 slice0_155_8
  have t9 := append summand0_155 177 9 _ _ t8 slice0_155_9
  have t10 := append summand0_155 186 9 _ _ t9 slice0_155_10
  have t11 := append summand0_155 195 9 _ _ t10 slice0_155_11
  have t12 := append summand0_155 204 8 _ _ t11 slice0_155_12
  have t13 := append summand0_155 212 8 _ _ t12 slice0_155_13
  have t14 := append summand0_155 220 8 _ _ t13 slice0_155_14
  have t15 := append summand0_155 228 7 _ _ t14 slice0_155_15
  have t16 := append summand0_155 235 7 _ _ t15 slice0_155_16
  exact t16

theorem column0_155 : checked lookup 0 ⟨155,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_155 _ full0_155 (by decide +kernel)

end Sic4.Anchor.Measure
