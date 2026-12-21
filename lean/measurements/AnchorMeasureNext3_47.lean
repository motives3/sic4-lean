import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_47 : Fin (Pivots.extra 3) := ⟨47,by decide +kernel⟩
private def summand3_47 := stripe lookup 3 point3_47

private def pieces3_47 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_47 u.1 u.2)

private def piece3_47 (j : ℕ) := pieces3_47.getD j 0

private theorem slice3_47_0 : partSum summand3_47 0 59 = piece3_47 0 := by
  decide +kernel

private theorem slice3_47_1 : partSum summand3_47 59 25 = piece3_47 1 := by
  decide +kernel

private theorem slice3_47_2 : partSum summand3_47 84 19 = piece3_47 2 := by
  decide +kernel

private theorem slice3_47_3 : partSum summand3_47 103 16 = piece3_47 3 := by
  decide +kernel

private theorem slice3_47_4 : partSum summand3_47 119 14 = piece3_47 4 := by
  decide +kernel

private theorem slice3_47_5 : partSum summand3_47 133 12 = piece3_47 5 := by
  decide +kernel

private theorem slice3_47_6 : partSum summand3_47 145 11 = piece3_47 6 := by
  decide +kernel

private theorem full3_47 : partSum summand3_47 0 156 =
    piece3_47 0 + piece3_47 1 + piece3_47 2 + piece3_47 3 + piece3_47 4 + piece3_47 5 + piece3_47 6 := by
  have t1 := append summand3_47 59 25 _ _ slice3_47_0 slice3_47_1
  have t2 := append summand3_47 84 19 _ _ t1 slice3_47_2
  have t3 := append summand3_47 103 16 _ _ t2 slice3_47_3
  have t4 := append summand3_47 119 14 _ _ t3 slice3_47_4
  have t5 := append summand3_47 133 12 _ _ t4 slice3_47_5
  have t6 := append summand3_47 145 11 _ _ t5 slice3_47_6
  exact t6

theorem column3_47 : checked lookup 3 ⟨47,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_47 _ full3_47 (by decide +kernel)

end Sic4.Anchor.Measure
