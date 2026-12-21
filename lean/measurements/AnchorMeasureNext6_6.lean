import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point6_6 : Fin (Pivots.extra 6) := ⟨6,by decide +kernel⟩
private def summand6_6 := stripe lookup 6 point6_6

private def pieces6_6 : List ℤ := eval% (([
    (0,59),(59,25),(84,15)
    ] : List (ℕ × ℕ)).map fun u => partSum summand6_6 u.1 u.2)

private def piece6_6 (j : ℕ) := pieces6_6.getD j 0

private theorem slice6_6_0 : partSum summand6_6 0 59 = piece6_6 0 := by
  decide +kernel

private theorem slice6_6_1 : partSum summand6_6 59 25 = piece6_6 1 := by
  decide +kernel

private theorem slice6_6_2 : partSum summand6_6 84 15 = piece6_6 2 := by
  decide +kernel

private theorem full6_6 : partSum summand6_6 0 99 =
    piece6_6 0 + piece6_6 1 + piece6_6 2 := by
  have t1 := append summand6_6 59 25 _ _ slice6_6_0 slice6_6_1
  have t2 := append summand6_6 84 15 _ _ t1 slice6_6_2
  exact t2

theorem column6_6 : checked lookup 6 ⟨6,by decide +kernel⟩ :=
  checked_from_parts lookup 6 point6_6 _ full6_6 (by decide +kernel)

end Sic4.Anchor.Measure
