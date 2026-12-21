import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_26 : Fin (Pivots.extra 3) := ⟨26,by decide +kernel⟩
private def summand3_26 := stripe lookup 3 point3_26

private def pieces3_26 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_26 u.1 u.2)

private def piece3_26 (j : ℕ) := pieces3_26.getD j 0

private theorem slice3_26_0 : partSum summand3_26 0 59 = piece3_26 0 := by
  decide +kernel

private theorem slice3_26_1 : partSum summand3_26 59 25 = piece3_26 1 := by
  decide +kernel

private theorem slice3_26_2 : partSum summand3_26 84 19 = piece3_26 2 := by
  decide +kernel

private theorem slice3_26_3 : partSum summand3_26 103 16 = piece3_26 3 := by
  decide +kernel

private theorem slice3_26_4 : partSum summand3_26 119 14 = piece3_26 4 := by
  decide +kernel

private theorem slice3_26_5 : partSum summand3_26 133 12 = piece3_26 5 := by
  decide +kernel

private theorem slice3_26_6 : partSum summand3_26 145 11 = piece3_26 6 := by
  decide +kernel

private theorem full3_26 : partSum summand3_26 0 156 =
    piece3_26 0 + piece3_26 1 + piece3_26 2 + piece3_26 3 + piece3_26 4 + piece3_26 5 + piece3_26 6 := by
  have t1 := append summand3_26 59 25 _ _ slice3_26_0 slice3_26_1
  have t2 := append summand3_26 84 19 _ _ t1 slice3_26_2
  have t3 := append summand3_26 103 16 _ _ t2 slice3_26_3
  have t4 := append summand3_26 119 14 _ _ t3 slice3_26_4
  have t5 := append summand3_26 133 12 _ _ t4 slice3_26_5
  have t6 := append summand3_26 145 11 _ _ t5 slice3_26_6
  exact t6

theorem column3_26 : checked lookup 3 ⟨26,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_26 _ full3_26 (by decide +kernel)

end Sic4.Anchor.Measure
