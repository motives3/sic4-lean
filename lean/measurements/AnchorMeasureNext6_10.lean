import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point6_10 : Fin (Pivots.extra 6) := ⟨10,by decide +kernel⟩
private def summand6_10 := stripe lookup 6 point6_10

private def pieces6_10 : List ℤ := eval% (([
    (0,59),(59,25),(84,15)
    ] : List (ℕ × ℕ)).map fun u => partSum summand6_10 u.1 u.2)

private def piece6_10 (j : ℕ) := pieces6_10.getD j 0

private theorem slice6_10_0 : partSum summand6_10 0 59 = piece6_10 0 := by
  decide +kernel

private theorem slice6_10_1 : partSum summand6_10 59 25 = piece6_10 1 := by
  decide +kernel

private theorem slice6_10_2 : partSum summand6_10 84 15 = piece6_10 2 := by
  decide +kernel

private theorem full6_10 : partSum summand6_10 0 99 =
    piece6_10 0 + piece6_10 1 + piece6_10 2 := by
  have t1 := append summand6_10 59 25 _ _ slice6_10_0 slice6_10_1
  have t2 := append summand6_10 84 15 _ _ t1 slice6_10_2
  exact t2

theorem column6_10 : checked lookup 6 ⟨10,by decide +kernel⟩ :=
  checked_from_parts lookup 6 point6_10 _ full6_10 (by decide +kernel)

end Sic4.Anchor.Measure
