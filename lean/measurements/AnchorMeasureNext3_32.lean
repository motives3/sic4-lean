import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_32 : Fin (Pivots.extra 3) := ⟨32,by decide +kernel⟩
private def summand3_32 := stripe lookup 3 point3_32

private def pieces3_32 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_32 u.1 u.2)

private def piece3_32 (j : ℕ) := pieces3_32.getD j 0

private theorem slice3_32_0 : partSum summand3_32 0 59 = piece3_32 0 := by
  decide +kernel

private theorem slice3_32_1 : partSum summand3_32 59 25 = piece3_32 1 := by
  decide +kernel

private theorem slice3_32_2 : partSum summand3_32 84 19 = piece3_32 2 := by
  decide +kernel

private theorem slice3_32_3 : partSum summand3_32 103 16 = piece3_32 3 := by
  decide +kernel

private theorem slice3_32_4 : partSum summand3_32 119 14 = piece3_32 4 := by
  decide +kernel

private theorem slice3_32_5 : partSum summand3_32 133 12 = piece3_32 5 := by
  decide +kernel

private theorem slice3_32_6 : partSum summand3_32 145 11 = piece3_32 6 := by
  decide +kernel

private theorem full3_32 : partSum summand3_32 0 156 =
    piece3_32 0 + piece3_32 1 + piece3_32 2 + piece3_32 3 + piece3_32 4 + piece3_32 5 + piece3_32 6 := by
  have t1 := append summand3_32 59 25 _ _ slice3_32_0 slice3_32_1
  have t2 := append summand3_32 84 19 _ _ t1 slice3_32_2
  have t3 := append summand3_32 103 16 _ _ t2 slice3_32_3
  have t4 := append summand3_32 119 14 _ _ t3 slice3_32_4
  have t5 := append summand3_32 133 12 _ _ t4 slice3_32_5
  have t6 := append summand3_32 145 11 _ _ t5 slice3_32_6
  exact t6

theorem column3_32 : checked lookup 3 ⟨32,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_32 _ full3_32 (by decide +kernel)

end Sic4.Anchor.Measure
