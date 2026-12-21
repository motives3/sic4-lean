import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_135 : Fin (Pivots.extra 0) := ⟨135,by decide +kernel⟩
private def summand0_135 := stripe lookup 0 point0_135

private def pieces0_135 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_135 u.1 u.2)

private def piece0_135 (j : ℕ) := pieces0_135.getD j 0

private theorem slice0_135_0 : partSum summand0_135 0 59 = piece0_135 0 := by
  decide +kernel

private theorem slice0_135_1 : partSum summand0_135 59 25 = piece0_135 1 := by
  decide +kernel

private theorem slice0_135_2 : partSum summand0_135 84 19 = piece0_135 2 := by
  decide +kernel

private theorem slice0_135_3 : partSum summand0_135 103 16 = piece0_135 3 := by
  decide +kernel

private theorem slice0_135_4 : partSum summand0_135 119 14 = piece0_135 4 := by
  decide +kernel

private theorem slice0_135_5 : partSum summand0_135 133 12 = piece0_135 5 := by
  decide +kernel

private theorem slice0_135_6 : partSum summand0_135 145 11 = piece0_135 6 := by
  decide +kernel

private theorem slice0_135_7 : partSum summand0_135 156 11 = piece0_135 7 := by
  decide +kernel

private theorem slice0_135_8 : partSum summand0_135 167 10 = piece0_135 8 := by
  decide +kernel

private theorem slice0_135_9 : partSum summand0_135 177 9 = piece0_135 9 := by
  decide +kernel

private theorem slice0_135_10 : partSum summand0_135 186 9 = piece0_135 10 := by
  decide +kernel

private theorem slice0_135_11 : partSum summand0_135 195 9 = piece0_135 11 := by
  decide +kernel

private theorem slice0_135_12 : partSum summand0_135 204 8 = piece0_135 12 := by
  decide +kernel

private theorem slice0_135_13 : partSum summand0_135 212 8 = piece0_135 13 := by
  decide +kernel

private theorem slice0_135_14 : partSum summand0_135 220 8 = piece0_135 14 := by
  decide +kernel

private theorem slice0_135_15 : partSum summand0_135 228 7 = piece0_135 15 := by
  decide +kernel

private theorem slice0_135_16 : partSum summand0_135 235 7 = piece0_135 16 := by
  decide +kernel

private theorem full0_135 : partSum summand0_135 0 242 =
    piece0_135 0 + piece0_135 1 + piece0_135 2 + piece0_135 3 + piece0_135 4 + piece0_135 5 + piece0_135 6 + piece0_135 7 + piece0_135 8 + piece0_135 9 + piece0_135 10 + piece0_135 11 + piece0_135 12 + piece0_135 13 + piece0_135 14 + piece0_135 15 + piece0_135 16 := by
  have t1 := append summand0_135 59 25 _ _ slice0_135_0 slice0_135_1
  have t2 := append summand0_135 84 19 _ _ t1 slice0_135_2
  have t3 := append summand0_135 103 16 _ _ t2 slice0_135_3
  have t4 := append summand0_135 119 14 _ _ t3 slice0_135_4
  have t5 := append summand0_135 133 12 _ _ t4 slice0_135_5
  have t6 := append summand0_135 145 11 _ _ t5 slice0_135_6
  have t7 := append summand0_135 156 11 _ _ t6 slice0_135_7
  have t8 := append summand0_135 167 10 _ _ t7 slice0_135_8
  have t9 := append summand0_135 177 9 _ _ t8 slice0_135_9
  have t10 := append summand0_135 186 9 _ _ t9 slice0_135_10
  have t11 := append summand0_135 195 9 _ _ t10 slice0_135_11
  have t12 := append summand0_135 204 8 _ _ t11 slice0_135_12
  have t13 := append summand0_135 212 8 _ _ t12 slice0_135_13
  have t14 := append summand0_135 220 8 _ _ t13 slice0_135_14
  have t15 := append summand0_135 228 7 _ _ t14 slice0_135_15
  have t16 := append summand0_135 235 7 _ _ t15 slice0_135_16
  exact t16

theorem column0_135 : checked lookup 0 ⟨135,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_135 _ full0_135 (by decide +kernel)

end Sic4.Anchor.Measure
