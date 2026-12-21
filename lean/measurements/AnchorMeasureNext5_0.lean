import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point5_0 : Fin (Pivots.extra 5) := ⟨0,by decide +kernel⟩
private def summand5_0 := stripe lookup 5 point5_0

private def pieces5_0 : List ℤ := eval% (([
    (0,59),(59,25)
    ] : List (ℕ × ℕ)).map fun u => partSum summand5_0 u.1 u.2)

private def piece5_0 (j : ℕ) := pieces5_0.getD j 0

private theorem slice5_0_0 : partSum summand5_0 0 59 = piece5_0 0 := by
  decide +kernel

private theorem slice5_0_1 : partSum summand5_0 59 25 = piece5_0 1 := by
  decide +kernel

private theorem full5_0 : partSum summand5_0 0 84 =
    piece5_0 0 + piece5_0 1 := by
  have t1 := append summand5_0 59 25 _ _ slice5_0_0 slice5_0_1
  exact t1

theorem column5_0 : checked lookup 5 ⟨0,by decide +kernel⟩ :=
  checked_from_parts lookup 5 point5_0 _ full5_0 (by decide +kernel)

end Sic4.Anchor.Measure
