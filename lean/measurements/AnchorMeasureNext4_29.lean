import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point4_29 : Fin (Pivots.extra 4) := ⟨29,by decide +kernel⟩
private def summand4_29 := stripe lookup 4 point4_29

private def pieces4_29 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand4_29 u.1 u.2)

private def piece4_29 (j : ℕ) := pieces4_29.getD j 0

private theorem slice4_29_0 : partSum summand4_29 0 59 = piece4_29 0 := by
  decide +kernel

private theorem slice4_29_1 : partSum summand4_29 59 25 = piece4_29 1 := by
  decide +kernel

private theorem slice4_29_2 : partSum summand4_29 84 19 = piece4_29 2 := by
  decide +kernel

private theorem slice4_29_3 : partSum summand4_29 103 16 = piece4_29 3 := by
  decide +kernel

private theorem slice4_29_4 : partSum summand4_29 119 2 = piece4_29 4 := by
  decide +kernel

private theorem full4_29 : partSum summand4_29 0 121 =
    piece4_29 0 + piece4_29 1 + piece4_29 2 + piece4_29 3 + piece4_29 4 := by
  have t1 := append summand4_29 59 25 _ _ slice4_29_0 slice4_29_1
  have t2 := append summand4_29 84 19 _ _ t1 slice4_29_2
  have t3 := append summand4_29 103 16 _ _ t2 slice4_29_3
  have t4 := append summand4_29 119 2 _ _ t3 slice4_29_4
  exact t4

theorem column4_29 : checked lookup 4 ⟨29,by decide +kernel⟩ :=
  checked_from_parts lookup 4 point4_29 _ full4_29 (by decide +kernel)

end Sic4.Anchor.Measure
