import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_57 : Fin (Pivots.extra 0) := ⟨57,by decide +kernel⟩
private def summand0_57 := stripe lookup 0 point0_57

private def pieces0_57 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_57 u.1 u.2)

private def piece0_57 (j : ℕ) := pieces0_57.getD j 0

private theorem slice0_57_0 : partSum summand0_57 0 59 = piece0_57 0 := by
  decide +kernel

private theorem slice0_57_1 : partSum summand0_57 59 25 = piece0_57 1 := by
  decide +kernel

private theorem slice0_57_2 : partSum summand0_57 84 19 = piece0_57 2 := by
  decide +kernel

private theorem slice0_57_3 : partSum summand0_57 103 16 = piece0_57 3 := by
  decide +kernel

private theorem slice0_57_4 : partSum summand0_57 119 14 = piece0_57 4 := by
  decide +kernel

private theorem slice0_57_5 : partSum summand0_57 133 12 = piece0_57 5 := by
  decide +kernel

private theorem slice0_57_6 : partSum summand0_57 145 11 = piece0_57 6 := by
  decide +kernel

private theorem slice0_57_7 : partSum summand0_57 156 11 = piece0_57 7 := by
  decide +kernel

private theorem slice0_57_8 : partSum summand0_57 167 10 = piece0_57 8 := by
  decide +kernel

private theorem slice0_57_9 : partSum summand0_57 177 9 = piece0_57 9 := by
  decide +kernel

private theorem slice0_57_10 : partSum summand0_57 186 9 = piece0_57 10 := by
  decide +kernel

private theorem slice0_57_11 : partSum summand0_57 195 9 = piece0_57 11 := by
  decide +kernel

private theorem slice0_57_12 : partSum summand0_57 204 8 = piece0_57 12 := by
  decide +kernel

private theorem slice0_57_13 : partSum summand0_57 212 8 = piece0_57 13 := by
  decide +kernel

private theorem slice0_57_14 : partSum summand0_57 220 8 = piece0_57 14 := by
  decide +kernel

private theorem slice0_57_15 : partSum summand0_57 228 7 = piece0_57 15 := by
  decide +kernel

private theorem slice0_57_16 : partSum summand0_57 235 7 = piece0_57 16 := by
  decide +kernel

private theorem full0_57 : partSum summand0_57 0 242 =
    piece0_57 0 + piece0_57 1 + piece0_57 2 + piece0_57 3 + piece0_57 4 + piece0_57 5 + piece0_57 6 + piece0_57 7 + piece0_57 8 + piece0_57 9 + piece0_57 10 + piece0_57 11 + piece0_57 12 + piece0_57 13 + piece0_57 14 + piece0_57 15 + piece0_57 16 := by
  have t1 := append summand0_57 59 25 _ _ slice0_57_0 slice0_57_1
  have t2 := append summand0_57 84 19 _ _ t1 slice0_57_2
  have t3 := append summand0_57 103 16 _ _ t2 slice0_57_3
  have t4 := append summand0_57 119 14 _ _ t3 slice0_57_4
  have t5 := append summand0_57 133 12 _ _ t4 slice0_57_5
  have t6 := append summand0_57 145 11 _ _ t5 slice0_57_6
  have t7 := append summand0_57 156 11 _ _ t6 slice0_57_7
  have t8 := append summand0_57 167 10 _ _ t7 slice0_57_8
  have t9 := append summand0_57 177 9 _ _ t8 slice0_57_9
  have t10 := append summand0_57 186 9 _ _ t9 slice0_57_10
  have t11 := append summand0_57 195 9 _ _ t10 slice0_57_11
  have t12 := append summand0_57 204 8 _ _ t11 slice0_57_12
  have t13 := append summand0_57 212 8 _ _ t12 slice0_57_13
  have t14 := append summand0_57 220 8 _ _ t13 slice0_57_14
  have t15 := append summand0_57 228 7 _ _ t14 slice0_57_15
  have t16 := append summand0_57 235 7 _ _ t15 slice0_57_16
  exact t16

theorem column0_57 : checked lookup 0 ⟨57,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_57 _ full0_57 (by decide +kernel)

end Sic4.Anchor.Measure
