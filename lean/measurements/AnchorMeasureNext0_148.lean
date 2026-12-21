import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_148 : Fin (Pivots.extra 0) := ⟨148,by decide +kernel⟩
private def summand0_148 := stripe lookup 0 point0_148

private def pieces0_148 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_148 u.1 u.2)

private def piece0_148 (j : ℕ) := pieces0_148.getD j 0

private theorem slice0_148_0 : partSum summand0_148 0 59 = piece0_148 0 := by
  decide +kernel

private theorem slice0_148_1 : partSum summand0_148 59 25 = piece0_148 1 := by
  decide +kernel

private theorem slice0_148_2 : partSum summand0_148 84 19 = piece0_148 2 := by
  decide +kernel

private theorem slice0_148_3 : partSum summand0_148 103 16 = piece0_148 3 := by
  decide +kernel

private theorem slice0_148_4 : partSum summand0_148 119 14 = piece0_148 4 := by
  decide +kernel

private theorem slice0_148_5 : partSum summand0_148 133 12 = piece0_148 5 := by
  decide +kernel

private theorem slice0_148_6 : partSum summand0_148 145 11 = piece0_148 6 := by
  decide +kernel

private theorem slice0_148_7 : partSum summand0_148 156 11 = piece0_148 7 := by
  decide +kernel

private theorem slice0_148_8 : partSum summand0_148 167 10 = piece0_148 8 := by
  decide +kernel

private theorem slice0_148_9 : partSum summand0_148 177 9 = piece0_148 9 := by
  decide +kernel

private theorem slice0_148_10 : partSum summand0_148 186 9 = piece0_148 10 := by
  decide +kernel

private theorem slice0_148_11 : partSum summand0_148 195 9 = piece0_148 11 := by
  decide +kernel

private theorem slice0_148_12 : partSum summand0_148 204 8 = piece0_148 12 := by
  decide +kernel

private theorem slice0_148_13 : partSum summand0_148 212 8 = piece0_148 13 := by
  decide +kernel

private theorem slice0_148_14 : partSum summand0_148 220 8 = piece0_148 14 := by
  decide +kernel

private theorem slice0_148_15 : partSum summand0_148 228 7 = piece0_148 15 := by
  decide +kernel

private theorem slice0_148_16 : partSum summand0_148 235 7 = piece0_148 16 := by
  decide +kernel

private theorem full0_148 : partSum summand0_148 0 242 =
    piece0_148 0 + piece0_148 1 + piece0_148 2 + piece0_148 3 + piece0_148 4 + piece0_148 5 + piece0_148 6 + piece0_148 7 + piece0_148 8 + piece0_148 9 + piece0_148 10 + piece0_148 11 + piece0_148 12 + piece0_148 13 + piece0_148 14 + piece0_148 15 + piece0_148 16 := by
  have t1 := append summand0_148 59 25 _ _ slice0_148_0 slice0_148_1
  have t2 := append summand0_148 84 19 _ _ t1 slice0_148_2
  have t3 := append summand0_148 103 16 _ _ t2 slice0_148_3
  have t4 := append summand0_148 119 14 _ _ t3 slice0_148_4
  have t5 := append summand0_148 133 12 _ _ t4 slice0_148_5
  have t6 := append summand0_148 145 11 _ _ t5 slice0_148_6
  have t7 := append summand0_148 156 11 _ _ t6 slice0_148_7
  have t8 := append summand0_148 167 10 _ _ t7 slice0_148_8
  have t9 := append summand0_148 177 9 _ _ t8 slice0_148_9
  have t10 := append summand0_148 186 9 _ _ t9 slice0_148_10
  have t11 := append summand0_148 195 9 _ _ t10 slice0_148_11
  have t12 := append summand0_148 204 8 _ _ t11 slice0_148_12
  have t13 := append summand0_148 212 8 _ _ t12 slice0_148_13
  have t14 := append summand0_148 220 8 _ _ t13 slice0_148_14
  have t15 := append summand0_148 228 7 _ _ t14 slice0_148_15
  have t16 := append summand0_148 235 7 _ _ t15 slice0_148_16
  exact t16

theorem column0_148 : checked lookup 0 ⟨148,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_148 _ full0_148 (by decide +kernel)

end Sic4.Anchor.Measure
