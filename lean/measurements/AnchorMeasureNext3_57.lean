import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_57 : Fin (Pivots.extra 3) := ⟨57,by decide +kernel⟩
private def summand3_57 := stripe lookup 3 point3_57

private def pieces3_57 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_57 u.1 u.2)

private def piece3_57 (j : ℕ) := pieces3_57.getD j 0

private theorem slice3_57_0 : partSum summand3_57 0 59 = piece3_57 0 := by
  decide +kernel

private theorem slice3_57_1 : partSum summand3_57 59 25 = piece3_57 1 := by
  decide +kernel

private theorem slice3_57_2 : partSum summand3_57 84 19 = piece3_57 2 := by
  decide +kernel

private theorem slice3_57_3 : partSum summand3_57 103 16 = piece3_57 3 := by
  decide +kernel

private theorem slice3_57_4 : partSum summand3_57 119 14 = piece3_57 4 := by
  decide +kernel

private theorem slice3_57_5 : partSum summand3_57 133 12 = piece3_57 5 := by
  decide +kernel

private theorem slice3_57_6 : partSum summand3_57 145 11 = piece3_57 6 := by
  decide +kernel

private theorem full3_57 : partSum summand3_57 0 156 =
    piece3_57 0 + piece3_57 1 + piece3_57 2 + piece3_57 3 + piece3_57 4 + piece3_57 5 + piece3_57 6 := by
  have t1 := append summand3_57 59 25 _ _ slice3_57_0 slice3_57_1
  have t2 := append summand3_57 84 19 _ _ t1 slice3_57_2
  have t3 := append summand3_57 103 16 _ _ t2 slice3_57_3
  have t4 := append summand3_57 119 14 _ _ t3 slice3_57_4
  have t5 := append summand3_57 133 12 _ _ t4 slice3_57_5
  have t6 := append summand3_57 145 11 _ _ t5 slice3_57_6
  exact t6

theorem column3_57 : checked lookup 3 ⟨57,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_57 _ full3_57 (by decide +kernel)

end Sic4.Anchor.Measure
