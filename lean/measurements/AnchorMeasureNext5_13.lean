import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point5_13 : Fin (Pivots.extra 5) := ⟨13,by decide +kernel⟩
private def summand5_13 := stripe lookup 5 point5_13

private def pieces5_13 : List ℤ := eval% (([
    (0,59),(59,25)
    ] : List (ℕ × ℕ)).map fun u => partSum summand5_13 u.1 u.2)

private def piece5_13 (j : ℕ) := pieces5_13.getD j 0

private theorem slice5_13_0 : partSum summand5_13 0 59 = piece5_13 0 := by
  decide +kernel

private theorem slice5_13_1 : partSum summand5_13 59 25 = piece5_13 1 := by
  decide +kernel

private theorem full5_13 : partSum summand5_13 0 84 =
    piece5_13 0 + piece5_13 1 := by
  have t1 := append summand5_13 59 25 _ _ slice5_13_0 slice5_13_1
  exact t1

theorem column5_13 : checked lookup 5 ⟨13,by decide +kernel⟩ :=
  checked_from_parts lookup 5 point5_13 _ full5_13 (by decide +kernel)

end Sic4.Anchor.Measure
