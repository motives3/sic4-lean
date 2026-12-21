import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_50 : Fin (Pivots.extra 3) := ⟨50,by decide +kernel⟩
private def summand3_50 := stripe lookup 3 point3_50

private def pieces3_50 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_50 u.1 u.2)

private def piece3_50 (j : ℕ) := pieces3_50.getD j 0

private theorem slice3_50_0 : partSum summand3_50 0 59 = piece3_50 0 := by
  decide +kernel

private theorem slice3_50_1 : partSum summand3_50 59 25 = piece3_50 1 := by
  decide +kernel

private theorem slice3_50_2 : partSum summand3_50 84 19 = piece3_50 2 := by
  decide +kernel

private theorem slice3_50_3 : partSum summand3_50 103 16 = piece3_50 3 := by
  decide +kernel

private theorem slice3_50_4 : partSum summand3_50 119 14 = piece3_50 4 := by
  decide +kernel

private theorem slice3_50_5 : partSum summand3_50 133 12 = piece3_50 5 := by
  decide +kernel

private theorem slice3_50_6 : partSum summand3_50 145 11 = piece3_50 6 := by
  decide +kernel

private theorem full3_50 : partSum summand3_50 0 156 =
    piece3_50 0 + piece3_50 1 + piece3_50 2 + piece3_50 3 + piece3_50 4 + piece3_50 5 + piece3_50 6 := by
  have t1 := append summand3_50 59 25 _ _ slice3_50_0 slice3_50_1
  have t2 := append summand3_50 84 19 _ _ t1 slice3_50_2
  have t3 := append summand3_50 103 16 _ _ t2 slice3_50_3
  have t4 := append summand3_50 119 14 _ _ t3 slice3_50_4
  have t5 := append summand3_50 133 12 _ _ t4 slice3_50_5
  have t6 := append summand3_50 145 11 _ _ t5 slice3_50_6
  exact t6

theorem column3_50 : checked lookup 3 ⟨50,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_50 _ full3_50 (by decide +kernel)

end Sic4.Anchor.Measure
