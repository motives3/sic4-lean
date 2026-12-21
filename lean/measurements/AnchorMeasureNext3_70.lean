import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_70 : Fin (Pivots.extra 3) := ⟨70,by decide +kernel⟩
private def summand3_70 := stripe lookup 3 point3_70

private def pieces3_70 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_70 u.1 u.2)

private def piece3_70 (j : ℕ) := pieces3_70.getD j 0

private theorem slice3_70_0 : partSum summand3_70 0 59 = piece3_70 0 := by
  decide +kernel

private theorem slice3_70_1 : partSum summand3_70 59 25 = piece3_70 1 := by
  decide +kernel

private theorem slice3_70_2 : partSum summand3_70 84 19 = piece3_70 2 := by
  decide +kernel

private theorem slice3_70_3 : partSum summand3_70 103 16 = piece3_70 3 := by
  decide +kernel

private theorem slice3_70_4 : partSum summand3_70 119 14 = piece3_70 4 := by
  decide +kernel

private theorem slice3_70_5 : partSum summand3_70 133 12 = piece3_70 5 := by
  decide +kernel

private theorem slice3_70_6 : partSum summand3_70 145 11 = piece3_70 6 := by
  decide +kernel

private theorem full3_70 : partSum summand3_70 0 156 =
    piece3_70 0 + piece3_70 1 + piece3_70 2 + piece3_70 3 + piece3_70 4 + piece3_70 5 + piece3_70 6 := by
  have t1 := append summand3_70 59 25 _ _ slice3_70_0 slice3_70_1
  have t2 := append summand3_70 84 19 _ _ t1 slice3_70_2
  have t3 := append summand3_70 103 16 _ _ t2 slice3_70_3
  have t4 := append summand3_70 119 14 _ _ t3 slice3_70_4
  have t5 := append summand3_70 133 12 _ _ t4 slice3_70_5
  have t6 := append summand3_70 145 11 _ _ t5 slice3_70_6
  exact t6

theorem column3_70 : checked lookup 3 ⟨70,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_70 _ full3_70 (by decide +kernel)

end Sic4.Anchor.Measure
