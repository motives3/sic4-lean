import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_25 : Fin (Pivots.extra 3) := ⟨25,by decide +kernel⟩
private def summand3_25 := stripe lookup 3 point3_25

private def pieces3_25 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_25 u.1 u.2)

private def piece3_25 (j : ℕ) := pieces3_25.getD j 0

private theorem slice3_25_0 : partSum summand3_25 0 59 = piece3_25 0 := by
  decide +kernel

private theorem slice3_25_1 : partSum summand3_25 59 25 = piece3_25 1 := by
  decide +kernel

private theorem slice3_25_2 : partSum summand3_25 84 19 = piece3_25 2 := by
  decide +kernel

private theorem slice3_25_3 : partSum summand3_25 103 16 = piece3_25 3 := by
  decide +kernel

private theorem slice3_25_4 : partSum summand3_25 119 14 = piece3_25 4 := by
  decide +kernel

private theorem slice3_25_5 : partSum summand3_25 133 12 = piece3_25 5 := by
  decide +kernel

private theorem slice3_25_6 : partSum summand3_25 145 11 = piece3_25 6 := by
  decide +kernel

private theorem full3_25 : partSum summand3_25 0 156 =
    piece3_25 0 + piece3_25 1 + piece3_25 2 + piece3_25 3 + piece3_25 4 + piece3_25 5 + piece3_25 6 := by
  have t1 := append summand3_25 59 25 _ _ slice3_25_0 slice3_25_1
  have t2 := append summand3_25 84 19 _ _ t1 slice3_25_2
  have t3 := append summand3_25 103 16 _ _ t2 slice3_25_3
  have t4 := append summand3_25 119 14 _ _ t3 slice3_25_4
  have t5 := append summand3_25 133 12 _ _ t4 slice3_25_5
  have t6 := append summand3_25 145 11 _ _ t5 slice3_25_6
  exact t6

theorem column3_25 : checked lookup 3 ⟨25,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_25 _ full3_25 (by decide +kernel)

end Sic4.Anchor.Measure
