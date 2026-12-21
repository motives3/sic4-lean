import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_22 : Fin (Pivots.extra 3) := ⟨22,by decide +kernel⟩
private def summand3_22 := stripe lookup 3 point3_22

private def pieces3_22 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_22 u.1 u.2)

private def piece3_22 (j : ℕ) := pieces3_22.getD j 0

private theorem slice3_22_0 : partSum summand3_22 0 59 = piece3_22 0 := by
  decide +kernel

private theorem slice3_22_1 : partSum summand3_22 59 25 = piece3_22 1 := by
  decide +kernel

private theorem slice3_22_2 : partSum summand3_22 84 19 = piece3_22 2 := by
  decide +kernel

private theorem slice3_22_3 : partSum summand3_22 103 16 = piece3_22 3 := by
  decide +kernel

private theorem slice3_22_4 : partSum summand3_22 119 14 = piece3_22 4 := by
  decide +kernel

private theorem slice3_22_5 : partSum summand3_22 133 12 = piece3_22 5 := by
  decide +kernel

private theorem slice3_22_6 : partSum summand3_22 145 11 = piece3_22 6 := by
  decide +kernel

private theorem full3_22 : partSum summand3_22 0 156 =
    piece3_22 0 + piece3_22 1 + piece3_22 2 + piece3_22 3 + piece3_22 4 + piece3_22 5 + piece3_22 6 := by
  have t1 := append summand3_22 59 25 _ _ slice3_22_0 slice3_22_1
  have t2 := append summand3_22 84 19 _ _ t1 slice3_22_2
  have t3 := append summand3_22 103 16 _ _ t2 slice3_22_3
  have t4 := append summand3_22 119 14 _ _ t3 slice3_22_4
  have t5 := append summand3_22 133 12 _ _ t4 slice3_22_5
  have t6 := append summand3_22 145 11 _ _ t5 slice3_22_6
  exact t6

theorem column3_22 : checked lookup 3 ⟨22,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_22 _ full3_22 (by decide +kernel)

end Sic4.Anchor.Measure
