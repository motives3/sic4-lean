import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point0_77 : Fin (Pivots.extra 0) := ⟨77,by decide +kernel⟩
private def summand0_77 := stripe lookup 0 point0_77

private def pieces0_77 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11),(156,11),(167,10),(177,9),(186,9),(195,9),(204,8),(212,8),(220,8),(228,7),(235,7)
    ] : List (ℕ × ℕ)).map fun u => partSum summand0_77 u.1 u.2)

private def piece0_77 (j : ℕ) := pieces0_77.getD j 0

private theorem slice0_77_0 : partSum summand0_77 0 59 = piece0_77 0 := by
  decide +kernel

private theorem slice0_77_1 : partSum summand0_77 59 25 = piece0_77 1 := by
  decide +kernel

private theorem slice0_77_2 : partSum summand0_77 84 19 = piece0_77 2 := by
  decide +kernel

private theorem slice0_77_3 : partSum summand0_77 103 16 = piece0_77 3 := by
  decide +kernel

private theorem slice0_77_4 : partSum summand0_77 119 14 = piece0_77 4 := by
  decide +kernel

private theorem slice0_77_5 : partSum summand0_77 133 12 = piece0_77 5 := by
  decide +kernel

private theorem slice0_77_6 : partSum summand0_77 145 11 = piece0_77 6 := by
  decide +kernel

private theorem slice0_77_7 : partSum summand0_77 156 11 = piece0_77 7 := by
  decide +kernel

private theorem slice0_77_8 : partSum summand0_77 167 10 = piece0_77 8 := by
  decide +kernel

private theorem slice0_77_9 : partSum summand0_77 177 9 = piece0_77 9 := by
  decide +kernel

private theorem slice0_77_10 : partSum summand0_77 186 9 = piece0_77 10 := by
  decide +kernel

private theorem slice0_77_11 : partSum summand0_77 195 9 = piece0_77 11 := by
  decide +kernel

private theorem slice0_77_12 : partSum summand0_77 204 8 = piece0_77 12 := by
  decide +kernel

private theorem slice0_77_13 : partSum summand0_77 212 8 = piece0_77 13 := by
  decide +kernel

private theorem slice0_77_14 : partSum summand0_77 220 8 = piece0_77 14 := by
  decide +kernel

private theorem slice0_77_15 : partSum summand0_77 228 7 = piece0_77 15 := by
  decide +kernel

private theorem slice0_77_16 : partSum summand0_77 235 7 = piece0_77 16 := by
  decide +kernel

private theorem full0_77 : partSum summand0_77 0 242 =
    piece0_77 0 + piece0_77 1 + piece0_77 2 + piece0_77 3 + piece0_77 4 + piece0_77 5 + piece0_77 6 + piece0_77 7 + piece0_77 8 + piece0_77 9 + piece0_77 10 + piece0_77 11 + piece0_77 12 + piece0_77 13 + piece0_77 14 + piece0_77 15 + piece0_77 16 := by
  have t1 := append summand0_77 59 25 _ _ slice0_77_0 slice0_77_1
  have t2 := append summand0_77 84 19 _ _ t1 slice0_77_2
  have t3 := append summand0_77 103 16 _ _ t2 slice0_77_3
  have t4 := append summand0_77 119 14 _ _ t3 slice0_77_4
  have t5 := append summand0_77 133 12 _ _ t4 slice0_77_5
  have t6 := append summand0_77 145 11 _ _ t5 slice0_77_6
  have t7 := append summand0_77 156 11 _ _ t6 slice0_77_7
  have t8 := append summand0_77 167 10 _ _ t7 slice0_77_8
  have t9 := append summand0_77 177 9 _ _ t8 slice0_77_9
  have t10 := append summand0_77 186 9 _ _ t9 slice0_77_10
  have t11 := append summand0_77 195 9 _ _ t10 slice0_77_11
  have t12 := append summand0_77 204 8 _ _ t11 slice0_77_12
  have t13 := append summand0_77 212 8 _ _ t12 slice0_77_13
  have t14 := append summand0_77 220 8 _ _ t13 slice0_77_14
  have t15 := append summand0_77 228 7 _ _ t14 slice0_77_15
  have t16 := append summand0_77 235 7 _ _ t15 slice0_77_16
  exact t16

theorem column0_77 : checked lookup 0 ⟨77,by decide +kernel⟩ :=
  checked_from_parts lookup 0 point0_77 _ full0_77 (by decide +kernel)

end Sic4.Anchor.Measure
