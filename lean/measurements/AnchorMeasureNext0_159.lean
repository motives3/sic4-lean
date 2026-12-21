import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_159 : Fin (Pivots.extra 0) := ⟨159,by decide +kernel⟩
private def summand0_159 := stripe lookup 0 point0_159

private def pieces0_159 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_159 u.1 u.2)

private def piece0_159 (j : ℕ) := pieces0_159.getD j 0

private theorem slice0_159_0 : partSum summand0_159 0 59 = piece0_159 0 := by
  decide +kernel

private theorem slice0_159_1 : partSum summand0_159 59 25 = piece0_159 1 := by
  decide +kernel

private theorem slice0_159_2 : partSum summand0_159 84 19 = piece0_159 2 := by
  decide +kernel

private theorem slice0_159_3 : partSum summand0_159 103 16 = piece0_159 3 := by
  decide +kernel

private theorem slice0_159_4 : partSum summand0_159 119 14 = piece0_159 4 := by
  decide +kernel

private theorem slice0_159_5 : partSum summand0_159 133 12 = piece0_159 5 := by
  decide +kernel

private theorem slice0_159_6 : partSum summand0_159 145 11 = piece0_159 6 := by
  decide +kernel

private theorem slice0_159_7 : partSum summand0_159 156 11 = piece0_159 7 := by
  decide +kernel

private theorem slice0_159_8 : partSum summand0_159 167 10 = piece0_159 8 := by
  decide +kernel

private theorem slice0_159_9 : partSum summand0_159 177 9 = piece0_159 9 := by
  decide +kernel

private theorem slice0_159_10 : partSum summand0_159 186 9 = piece0_159 10 := by
  decide +kernel

private theorem slice0_159_11 : partSum summand0_159 195 9 = piece0_159 11 := by
  decide +kernel

private theorem slice0_159_12 : partSum summand0_159 204 8 = piece0_159 12 := by
  decide +kernel

private theorem slice0_159_13 : partSum summand0_159 212 8 = piece0_159 13 := by
  decide +kernel

private theorem slice0_159_14 : partSum summand0_159 220 8 = piece0_159 14 := by
  decide +kernel

private theorem slice0_159_15 : partSum summand0_159 228 7 = piece0_159 15 := by
  decide +kernel

private theorem slice0_159_16 : partSum summand0_159 235 7 = piece0_159 16 := by
  decide +kernel

private theorem full0_159 : partSum summand0_159 0 242 =
    piece0_159 0 + piece0_159 1 + piece0_159 2 + piece0_159 3 + piece0_159 4 + piece0_159 5 + piece0_159 6 + piece0_159 7 + piece0_159 8 + piece0_159 9 + piece0_159 10 + piece0_159 11 + piece0_159 12 + piece0_159 13 + piece0_159 14 + piece0_159 15 + piece0_159 16 := by
  have t1 := append summand0_159 59 25 _ _ slice0_159_0 slice0_159_1
  have t2 := append summand0_159 84 19 _ _ t1 slice0_159_2
  have t3 := append summand0_159 103 16 _ _ t2 slice0_159_3
  have t4 := append summand0_159 119 14 _ _ t3 slice0_159_4
  have t5 := append summand0_159 133 12 _ _ t4 slice0_159_5
  have t6 := append summand0_159 145 11 _ _ t5 slice0_159_6
  have t7 := append summand0_159 156 11 _ _ t6 slice0_159_7
  have t8 := append summand0_159 167 10 _ _ t7 slice0_159_8
  have t9 := append summand0_159 177 9 _ _ t8 slice0_159_9
  have t10 := append summand0_159 186 9 _ _ t9 slice0_159_10
  have t11 := append summand0_159 195 9 _ _ t10 slice0_159_11
  have t12 := append summand0_159 204 8 _ _ t11 slice0_159_12
  have t13 := append summand0_159 212 8 _ _ t12 slice0_159_13
  have t14 := append summand0_159 220 8 _ _ t13 slice0_159_14
  have t15 := append summand0_159 228 7 _ _ t14 slice0_159_15
  have t16 := append summand0_159 235 7 _ _ t15 slice0_159_16
  exact t16

theorem column0_159 : checked lookup 0 ⟨159,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_159 _ full0_159 (by decide +kernel)

end Sic4.Anchor.Measure
