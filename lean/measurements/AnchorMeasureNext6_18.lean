import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point6_18 : Fin (Pivots.extra 6) := ⟨18,by decide +kernel⟩
private def summand6_18 := stripe lookup 6 point6_18

private def pieces6_18 : List ℤ := eval% (([
    (0,59),(59,25),(84,15)
    ] : List (ℕ × ℕ)).map fun u => partSum summand6_18 u.1 u.2)

private def piece6_18 (j : ℕ) := pieces6_18.getD j 0

private theorem slice6_18_0 : partSum summand6_18 0 59 = piece6_18 0 := by
  decide +kernel

private theorem slice6_18_1 : partSum summand6_18 59 25 = piece6_18 1 := by
  decide +kernel

private theorem slice6_18_2 : partSum summand6_18 84 15 = piece6_18 2 := by
  decide +kernel

private theorem full6_18 : partSum summand6_18 0 99 =
    piece6_18 0 + piece6_18 1 + piece6_18 2 := by
  have t1 := append summand6_18 59 25 _ _ slice6_18_0 slice6_18_1
  have t2 := append summand6_18 84 15 _ _ t1 slice6_18_2
  exact t2

theorem column6_18 : checked lookup 6 ⟨18,by decide +kernel⟩ :=
  checked_from_parts lookup 6 point6_18 _ full6_18 (by decide +kernel)

end Sic4.Anchor.Measure
