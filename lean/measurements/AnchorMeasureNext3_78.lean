import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_78 : Fin (Pivots.extra 3) := ⟨78,by decide +kernel⟩
private def summand3_78 := stripe lookup 3 point3_78

private def pieces3_78 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_78 u.1 u.2)

private def piece3_78 (j : ℕ) := pieces3_78.getD j 0

private theorem slice3_78_0 : partSum summand3_78 0 59 = piece3_78 0 := by
  decide +kernel

private theorem slice3_78_1 : partSum summand3_78 59 25 = piece3_78 1 := by
  decide +kernel

private theorem slice3_78_2 : partSum summand3_78 84 19 = piece3_78 2 := by
  decide +kernel

private theorem slice3_78_3 : partSum summand3_78 103 16 = piece3_78 3 := by
  decide +kernel

private theorem slice3_78_4 : partSum summand3_78 119 14 = piece3_78 4 := by
  decide +kernel

private theorem slice3_78_5 : partSum summand3_78 133 12 = piece3_78 5 := by
  decide +kernel

private theorem slice3_78_6 : partSum summand3_78 145 11 = piece3_78 6 := by
  decide +kernel

private theorem full3_78 : partSum summand3_78 0 156 =
    piece3_78 0 + piece3_78 1 + piece3_78 2 + piece3_78 3 + piece3_78 4 + piece3_78 5 + piece3_78 6 := by
  have t1 := append summand3_78 59 25 _ _ slice3_78_0 slice3_78_1
  have t2 := append summand3_78 84 19 _ _ t1 slice3_78_2
  have t3 := append summand3_78 103 16 _ _ t2 slice3_78_3
  have t4 := append summand3_78 119 14 _ _ t3 slice3_78_4
  have t5 := append summand3_78 133 12 _ _ t4 slice3_78_5
  have t6 := append summand3_78 145 11 _ _ t5 slice3_78_6
  exact t6

theorem column3_78 : checked lookup 3 ⟨78,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_78 _ full3_78 (by decide +kernel)

end Sic4.Anchor.Measure
