import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point6_2 : Fin (Pivots.extra 6) := ⟨2,by decide +kernel⟩
private def summand6_2 := stripe lookup 6 point6_2

private def pieces6_2 : List ℤ := eval% (([
    (0,59),(59,25),(84,15)
    ] : List (ℕ × ℕ)).map fun u => partSum summand6_2 u.1 u.2)

private def piece6_2 (j : ℕ) := pieces6_2.getD j 0

private theorem slice6_2_0 : partSum summand6_2 0 59 = piece6_2 0 := by
  decide +kernel

private theorem slice6_2_1 : partSum summand6_2 59 25 = piece6_2 1 := by
  decide +kernel

private theorem slice6_2_2 : partSum summand6_2 84 15 = piece6_2 2 := by
  decide +kernel

private theorem full6_2 : partSum summand6_2 0 99 =
    piece6_2 0 + piece6_2 1 + piece6_2 2 := by
  have t1 := append summand6_2 59 25 _ _ slice6_2_0 slice6_2_1
  have t2 := append summand6_2 84 15 _ _ t1 slice6_2_2
  exact t2

theorem column6_2 : checked lookup 6 ⟨2,by decide +kernel⟩ :=
  checked_from_parts lookup 6 point6_2 _ full6_2 (by decide +kernel)

end Sic4.Anchor.Measure
