import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_23 : Fin (Pivots.extra 3) := ⟨23,by decide +kernel⟩
private def summand3_23 := stripe lookup 3 point3_23

private def pieces3_23 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_23 u.1 u.2)

private def piece3_23 (j : ℕ) := pieces3_23.getD j 0

private theorem slice3_23_0 : partSum summand3_23 0 59 = piece3_23 0 := by
  decide +kernel

private theorem slice3_23_1 : partSum summand3_23 59 25 = piece3_23 1 := by
  decide +kernel

private theorem slice3_23_2 : partSum summand3_23 84 19 = piece3_23 2 := by
  decide +kernel

private theorem slice3_23_3 : partSum summand3_23 103 16 = piece3_23 3 := by
  decide +kernel

private theorem slice3_23_4 : partSum summand3_23 119 14 = piece3_23 4 := by
  decide +kernel

private theorem slice3_23_5 : partSum summand3_23 133 12 = piece3_23 5 := by
  decide +kernel

private theorem slice3_23_6 : partSum summand3_23 145 11 = piece3_23 6 := by
  decide +kernel

private theorem full3_23 : partSum summand3_23 0 156 =
    piece3_23 0 + piece3_23 1 + piece3_23 2 + piece3_23 3 + piece3_23 4 + piece3_23 5 + piece3_23 6 := by
  have t1 := append summand3_23 59 25 _ _ slice3_23_0 slice3_23_1
  have t2 := append summand3_23 84 19 _ _ t1 slice3_23_2
  have t3 := append summand3_23 103 16 _ _ t2 slice3_23_3
  have t4 := append summand3_23 119 14 _ _ t3 slice3_23_4
  have t5 := append summand3_23 133 12 _ _ t4 slice3_23_5
  have t6 := append summand3_23 145 11 _ _ t5 slice3_23_6
  exact t6

theorem column3_23 : checked lookup 3 ⟨23,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_23 _ full3_23 (by decide +kernel)

end Sic4.Anchor.Measure
