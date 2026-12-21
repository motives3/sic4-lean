import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point4_41 : Fin (Pivots.extra 4) := ⟨41,by decide +kernel⟩
private def summand4_41 := stripe lookup 4 point4_41

private def pieces4_41 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand4_41 u.1 u.2)

private def piece4_41 (j : ℕ) := pieces4_41.getD j 0

private theorem slice4_41_0 : partSum summand4_41 0 59 = piece4_41 0 := by
  decide +kernel

private theorem slice4_41_1 : partSum summand4_41 59 25 = piece4_41 1 := by
  decide +kernel

private theorem slice4_41_2 : partSum summand4_41 84 19 = piece4_41 2 := by
  decide +kernel

private theorem slice4_41_3 : partSum summand4_41 103 16 = piece4_41 3 := by
  decide +kernel

private theorem slice4_41_4 : partSum summand4_41 119 2 = piece4_41 4 := by
  decide +kernel

private theorem full4_41 : partSum summand4_41 0 121 =
    piece4_41 0 + piece4_41 1 + piece4_41 2 + piece4_41 3 + piece4_41 4 := by
  have t1 := append summand4_41 59 25 _ _ slice4_41_0 slice4_41_1
  have t2 := append summand4_41 84 19 _ _ t1 slice4_41_2
  have t3 := append summand4_41 103 16 _ _ t2 slice4_41_3
  have t4 := append summand4_41 119 2 _ _ t3 slice4_41_4
  exact t4

theorem column4_41 : checked lookup 4 ⟨41,by decide +kernel⟩ :=
  checked_from_parts lookup 4 point4_41 _ full4_41 (by decide +kernel)

end Sic4.Anchor.Measure
