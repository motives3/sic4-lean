import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point6_12 : Fin (Pivots.extra 6) := ⟨12,by decide +kernel⟩
private def summand6_12 := stripe lookup 6 point6_12

private def pieces6_12 : List ℤ := eval% (([
    (0,59),(59,25),(84,15)
    ] : List (ℕ × ℕ)).map fun u => partSum summand6_12 u.1 u.2)

private def piece6_12 (j : ℕ) := pieces6_12.getD j 0

private theorem slice6_12_0 : partSum summand6_12 0 59 = piece6_12 0 := by
  decide +kernel

private theorem slice6_12_1 : partSum summand6_12 59 25 = piece6_12 1 := by
  decide +kernel

private theorem slice6_12_2 : partSum summand6_12 84 15 = piece6_12 2 := by
  decide +kernel

private theorem full6_12 : partSum summand6_12 0 99 =
    piece6_12 0 + piece6_12 1 + piece6_12 2 := by
  have t1 := append summand6_12 59 25 _ _ slice6_12_0 slice6_12_1
  have t2 := append summand6_12 84 15 _ _ t1 slice6_12_2
  exact t2

theorem column6_12 : checked lookup 6 ⟨12,by decide +kernel⟩ :=
  checked_from_parts lookup 6 point6_12 _ full6_12 (by decide +kernel)

end Sic4.Anchor.Measure
