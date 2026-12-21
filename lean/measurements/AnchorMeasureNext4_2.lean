import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point4_2 : Fin (Pivots.extra 4) := ⟨2,by decide +kernel⟩
private def summand4_2 := stripe lookup 4 point4_2

private def pieces4_2 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand4_2 u.1 u.2)

private def piece4_2 (j : ℕ) := pieces4_2.getD j 0

private theorem slice4_2_0 : partSum summand4_2 0 59 = piece4_2 0 := by
  decide +kernel

private theorem slice4_2_1 : partSum summand4_2 59 25 = piece4_2 1 := by
  decide +kernel

private theorem slice4_2_2 : partSum summand4_2 84 19 = piece4_2 2 := by
  decide +kernel

private theorem slice4_2_3 : partSum summand4_2 103 16 = piece4_2 3 := by
  decide +kernel

private theorem slice4_2_4 : partSum summand4_2 119 2 = piece4_2 4 := by
  decide +kernel

private theorem full4_2 : partSum summand4_2 0 121 =
    piece4_2 0 + piece4_2 1 + piece4_2 2 + piece4_2 3 + piece4_2 4 := by
  have t1 := append summand4_2 59 25 _ _ slice4_2_0 slice4_2_1
  have t2 := append summand4_2 84 19 _ _ t1 slice4_2_2
  have t3 := append summand4_2 103 16 _ _ t2 slice4_2_3
  have t4 := append summand4_2 119 2 _ _ t3 slice4_2_4
  exact t4

theorem column4_2 : checked lookup 4 ⟨2,by decide +kernel⟩ :=
  checked_from_parts lookup 4 point4_2 _ full4_2 (by decide +kernel)

end Sic4.Anchor.Measure
