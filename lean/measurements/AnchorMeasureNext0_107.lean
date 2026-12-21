import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_107 : Fin (Pivots.extra 0) := ⟨107,by decide +kernel⟩
private def summand0_107 := stripe lookup 0 point0_107

private def pieces0_107 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_107 u.1 u.2)

private def piece0_107 (j : ℕ) := pieces0_107.getD j 0

private theorem slice0_107_0 : partSum summand0_107 0 59 = piece0_107 0 := by
  decide +kernel

private theorem slice0_107_1 : partSum summand0_107 59 25 = piece0_107 1 := by
  decide +kernel

private theorem slice0_107_2 : partSum summand0_107 84 19 = piece0_107 2 := by
  decide +kernel

private theorem slice0_107_3 : partSum summand0_107 103 16 = piece0_107 3 := by
  decide +kernel

private theorem slice0_107_4 : partSum summand0_107 119 14 = piece0_107 4 := by
  decide +kernel

private theorem slice0_107_5 : partSum summand0_107 133 12 = piece0_107 5 := by
  decide +kernel

private theorem slice0_107_6 : partSum summand0_107 145 11 = piece0_107 6 := by
  decide +kernel

private theorem slice0_107_7 : partSum summand0_107 156 11 = piece0_107 7 := by
  decide +kernel

private theorem slice0_107_8 : partSum summand0_107 167 10 = piece0_107 8 := by
  decide +kernel

private theorem slice0_107_9 : partSum summand0_107 177 9 = piece0_107 9 := by
  decide +kernel

private theorem slice0_107_10 : partSum summand0_107 186 9 = piece0_107 10 := by
  decide +kernel

private theorem slice0_107_11 : partSum summand0_107 195 9 = piece0_107 11 := by
  decide +kernel

private theorem slice0_107_12 : partSum summand0_107 204 8 = piece0_107 12 := by
  decide +kernel

private theorem slice0_107_13 : partSum summand0_107 212 8 = piece0_107 13 := by
  decide +kernel

private theorem slice0_107_14 : partSum summand0_107 220 8 = piece0_107 14 := by
  decide +kernel

private theorem slice0_107_15 : partSum summand0_107 228 7 = piece0_107 15 := by
  decide +kernel

private theorem slice0_107_16 : partSum summand0_107 235 7 = piece0_107 16 := by
  decide +kernel

private theorem full0_107 : partSum summand0_107 0 242 =
    piece0_107 0 + piece0_107 1 + piece0_107 2 + piece0_107 3 + piece0_107 4 + piece0_107 5 + piece0_107 6 + piece0_107 7 + piece0_107 8 + piece0_107 9 + piece0_107 10 + piece0_107 11 + piece0_107 12 + piece0_107 13 + piece0_107 14 + piece0_107 15 + piece0_107 16 := by
  have t1 := append summand0_107 59 25 _ _ slice0_107_0 slice0_107_1
  have t2 := append summand0_107 84 19 _ _ t1 slice0_107_2
  have t3 := append summand0_107 103 16 _ _ t2 slice0_107_3
  have t4 := append summand0_107 119 14 _ _ t3 slice0_107_4
  have t5 := append summand0_107 133 12 _ _ t4 slice0_107_5
  have t6 := append summand0_107 145 11 _ _ t5 slice0_107_6
  have t7 := append summand0_107 156 11 _ _ t6 slice0_107_7
  have t8 := append summand0_107 167 10 _ _ t7 slice0_107_8
  have t9 := append summand0_107 177 9 _ _ t8 slice0_107_9
  have t10 := append summand0_107 186 9 _ _ t9 slice0_107_10
  have t11 := append summand0_107 195 9 _ _ t10 slice0_107_11
  have t12 := append summand0_107 204 8 _ _ t11 slice0_107_12
  have t13 := append summand0_107 212 8 _ _ t12 slice0_107_13
  have t14 := append summand0_107 220 8 _ _ t13 slice0_107_14
  have t15 := append summand0_107 228 7 _ _ t14 slice0_107_15
  have t16 := append summand0_107 235 7 _ _ t15 slice0_107_16
  exact t16

theorem column0_107 : checked lookup 0 ⟨107,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_107 _ full0_107 (by decide +kernel)

end Sic4.Anchor.Measure
