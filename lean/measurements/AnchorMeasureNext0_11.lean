import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_11 : Fin (Pivots.extra 0) := ⟨11,by decide +kernel⟩
private def summand0_11 := stripe lookup 0 point0_11

private def pieces0_11 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_11 u.1 u.2)

private def piece0_11 (j : ℕ) := pieces0_11.getD j 0

private theorem slice0_11_0 : partSum summand0_11 0 59 = piece0_11 0 := by
  decide +kernel

private theorem slice0_11_1 : partSum summand0_11 59 25 = piece0_11 1 := by
  decide +kernel

private theorem slice0_11_2 : partSum summand0_11 84 19 = piece0_11 2 := by
  decide +kernel

private theorem slice0_11_3 : partSum summand0_11 103 16 = piece0_11 3 := by
  decide +kernel

private theorem slice0_11_4 : partSum summand0_11 119 14 = piece0_11 4 := by
  decide +kernel

private theorem slice0_11_5 : partSum summand0_11 133 12 = piece0_11 5 := by
  decide +kernel

private theorem slice0_11_6 : partSum summand0_11 145 11 = piece0_11 6 := by
  decide +kernel

private theorem slice0_11_7 : partSum summand0_11 156 11 = piece0_11 7 := by
  decide +kernel

private theorem slice0_11_8 : partSum summand0_11 167 10 = piece0_11 8 := by
  decide +kernel

private theorem slice0_11_9 : partSum summand0_11 177 9 = piece0_11 9 := by
  decide +kernel

private theorem slice0_11_10 : partSum summand0_11 186 9 = piece0_11 10 := by
  decide +kernel

private theorem slice0_11_11 : partSum summand0_11 195 9 = piece0_11 11 := by
  decide +kernel

private theorem slice0_11_12 : partSum summand0_11 204 8 = piece0_11 12 := by
  decide +kernel

private theorem slice0_11_13 : partSum summand0_11 212 8 = piece0_11 13 := by
  decide +kernel

private theorem slice0_11_14 : partSum summand0_11 220 8 = piece0_11 14 := by
  decide +kernel

private theorem slice0_11_15 : partSum summand0_11 228 7 = piece0_11 15 := by
  decide +kernel

private theorem slice0_11_16 : partSum summand0_11 235 7 = piece0_11 16 := by
  decide +kernel

private theorem full0_11 : partSum summand0_11 0 242 =
    piece0_11 0 + piece0_11 1 + piece0_11 2 + piece0_11 3 + piece0_11 4 + piece0_11 5 + piece0_11 6 + piece0_11 7 + piece0_11 8 + piece0_11 9 + piece0_11 10 + piece0_11 11 + piece0_11 12 + piece0_11 13 + piece0_11 14 + piece0_11 15 + piece0_11 16 := by
  have t1 := append summand0_11 59 25 _ _ slice0_11_0 slice0_11_1
  have t2 := append summand0_11 84 19 _ _ t1 slice0_11_2
  have t3 := append summand0_11 103 16 _ _ t2 slice0_11_3
  have t4 := append summand0_11 119 14 _ _ t3 slice0_11_4
  have t5 := append summand0_11 133 12 _ _ t4 slice0_11_5
  have t6 := append summand0_11 145 11 _ _ t5 slice0_11_6
  have t7 := append summand0_11 156 11 _ _ t6 slice0_11_7
  have t8 := append summand0_11 167 10 _ _ t7 slice0_11_8
  have t9 := append summand0_11 177 9 _ _ t8 slice0_11_9
  have t10 := append summand0_11 186 9 _ _ t9 slice0_11_10
  have t11 := append summand0_11 195 9 _ _ t10 slice0_11_11
  have t12 := append summand0_11 204 8 _ _ t11 slice0_11_12
  have t13 := append summand0_11 212 8 _ _ t12 slice0_11_13
  have t14 := append summand0_11 220 8 _ _ t13 slice0_11_14
  have t15 := append summand0_11 228 7 _ _ t14 slice0_11_15
  have t16 := append summand0_11 235 7 _ _ t15 slice0_11_16
  exact t16

theorem column0_11 : checked lookup 0 ⟨11,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_11 _ full0_11 (by decide +kernel)

end Sic4.Anchor.Measure
