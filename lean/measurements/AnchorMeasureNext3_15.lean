import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_15 : Fin (Pivots.extra 3) := ⟨15,by decide +kernel⟩
private def summand3_15 := stripe lookup 3 point3_15

private def pieces3_15 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_15 u.1 u.2)

private def piece3_15 (j : ℕ) := pieces3_15.getD j 0

private theorem slice3_15_0 : partSum summand3_15 0 59 = piece3_15 0 := by
  decide +kernel

private theorem slice3_15_1 : partSum summand3_15 59 25 = piece3_15 1 := by
  decide +kernel

private theorem slice3_15_2 : partSum summand3_15 84 19 = piece3_15 2 := by
  decide +kernel

private theorem slice3_15_3 : partSum summand3_15 103 16 = piece3_15 3 := by
  decide +kernel

private theorem slice3_15_4 : partSum summand3_15 119 14 = piece3_15 4 := by
  decide +kernel

private theorem slice3_15_5 : partSum summand3_15 133 12 = piece3_15 5 := by
  decide +kernel

private theorem slice3_15_6 : partSum summand3_15 145 11 = piece3_15 6 := by
  decide +kernel

private theorem full3_15 : partSum summand3_15 0 156 =
    piece3_15 0 + piece3_15 1 + piece3_15 2 + piece3_15 3 + piece3_15 4 + piece3_15 5 + piece3_15 6 := by
  have t1 := append summand3_15 59 25 _ _ slice3_15_0 slice3_15_1
  have t2 := append summand3_15 84 19 _ _ t1 slice3_15_2
  have t3 := append summand3_15 103 16 _ _ t2 slice3_15_3
  have t4 := append summand3_15 119 14 _ _ t3 slice3_15_4
  have t5 := append summand3_15 133 12 _ _ t4 slice3_15_5
  have t6 := append summand3_15 145 11 _ _ t5 slice3_15_6
  exact t6

theorem column3_15 : checked lookup 3 ⟨15,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_15 _ full3_15 (by decide +kernel)

end Sic4.Anchor.Measure
