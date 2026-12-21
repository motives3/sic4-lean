import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_167 : Fin (Pivots.extra 0) := ⟨167,by decide +kernel⟩
private def summand0_167 := stripe lookup 0 point0_167

private def pieces0_167 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_167 u.1 u.2)

private def piece0_167 (j : ℕ) := pieces0_167.getD j 0

private theorem slice0_167_0 : partSum summand0_167 0 59 = piece0_167 0 := by
  decide +kernel

private theorem slice0_167_1 : partSum summand0_167 59 25 = piece0_167 1 := by
  decide +kernel

private theorem slice0_167_2 : partSum summand0_167 84 19 = piece0_167 2 := by
  decide +kernel

private theorem slice0_167_3 : partSum summand0_167 103 16 = piece0_167 3 := by
  decide +kernel

private theorem slice0_167_4 : partSum summand0_167 119 14 = piece0_167 4 := by
  decide +kernel

private theorem slice0_167_5 : partSum summand0_167 133 12 = piece0_167 5 := by
  decide +kernel

private theorem slice0_167_6 : partSum summand0_167 145 11 = piece0_167 6 := by
  decide +kernel

private theorem slice0_167_7 : partSum summand0_167 156 11 = piece0_167 7 := by
  decide +kernel

private theorem slice0_167_8 : partSum summand0_167 167 10 = piece0_167 8 := by
  decide +kernel

private theorem slice0_167_9 : partSum summand0_167 177 9 = piece0_167 9 := by
  decide +kernel

private theorem slice0_167_10 : partSum summand0_167 186 9 = piece0_167 10 := by
  decide +kernel

private theorem slice0_167_11 : partSum summand0_167 195 9 = piece0_167 11 := by
  decide +kernel

private theorem slice0_167_12 : partSum summand0_167 204 8 = piece0_167 12 := by
  decide +kernel

private theorem slice0_167_13 : partSum summand0_167 212 8 = piece0_167 13 := by
  decide +kernel

private theorem slice0_167_14 : partSum summand0_167 220 8 = piece0_167 14 := by
  decide +kernel

private theorem slice0_167_15 : partSum summand0_167 228 7 = piece0_167 15 := by
  decide +kernel

private theorem slice0_167_16 : partSum summand0_167 235 7 = piece0_167 16 := by
  decide +kernel

private theorem full0_167 : partSum summand0_167 0 242 =
    piece0_167 0 + piece0_167 1 + piece0_167 2 + piece0_167 3 + piece0_167 4 + piece0_167 5 + piece0_167 6 + piece0_167 7 + piece0_167 8 + piece0_167 9 + piece0_167 10 + piece0_167 11 + piece0_167 12 + piece0_167 13 + piece0_167 14 + piece0_167 15 + piece0_167 16 := by
  have t1 := append summand0_167 59 25 _ _ slice0_167_0 slice0_167_1
  have t2 := append summand0_167 84 19 _ _ t1 slice0_167_2
  have t3 := append summand0_167 103 16 _ _ t2 slice0_167_3
  have t4 := append summand0_167 119 14 _ _ t3 slice0_167_4
  have t5 := append summand0_167 133 12 _ _ t4 slice0_167_5
  have t6 := append summand0_167 145 11 _ _ t5 slice0_167_6
  have t7 := append summand0_167 156 11 _ _ t6 slice0_167_7
  have t8 := append summand0_167 167 10 _ _ t7 slice0_167_8
  have t9 := append summand0_167 177 9 _ _ t8 slice0_167_9
  have t10 := append summand0_167 186 9 _ _ t9 slice0_167_10
  have t11 := append summand0_167 195 9 _ _ t10 slice0_167_11
  have t12 := append summand0_167 204 8 _ _ t11 slice0_167_12
  have t13 := append summand0_167 212 8 _ _ t12 slice0_167_13
  have t14 := append summand0_167 220 8 _ _ t13 slice0_167_14
  have t15 := append summand0_167 228 7 _ _ t14 slice0_167_15
  have t16 := append summand0_167 235 7 _ _ t15 slice0_167_16
  exact t16

theorem column0_167 : checked lookup 0 ⟨167,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_167 _ full0_167 (by decide +kernel)

end Sic4.Anchor.Measure
