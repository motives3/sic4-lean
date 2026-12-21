import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point4_40 : Fin (Pivots.extra 4) := ⟨40,by decide +kernel⟩
private def summand4_40 := stripe lookup 4 point4_40

private def pieces4_40 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand4_40 u.1 u.2)

private def piece4_40 (j : ℕ) := pieces4_40.getD j 0

private theorem slice4_40_0 : partSum summand4_40 0 59 = piece4_40 0 := by
  decide +kernel

private theorem slice4_40_1 : partSum summand4_40 59 25 = piece4_40 1 := by
  decide +kernel

private theorem slice4_40_2 : partSum summand4_40 84 19 = piece4_40 2 := by
  decide +kernel

private theorem slice4_40_3 : partSum summand4_40 103 16 = piece4_40 3 := by
  decide +kernel

private theorem slice4_40_4 : partSum summand4_40 119 2 = piece4_40 4 := by
  decide +kernel

private theorem full4_40 : partSum summand4_40 0 121 =
    piece4_40 0 + piece4_40 1 + piece4_40 2 + piece4_40 3 + piece4_40 4 := by
  have t1 := append summand4_40 59 25 _ _ slice4_40_0 slice4_40_1
  have t2 := append summand4_40 84 19 _ _ t1 slice4_40_2
  have t3 := append summand4_40 103 16 _ _ t2 slice4_40_3
  have t4 := append summand4_40 119 2 _ _ t3 slice4_40_4
  exact t4

theorem column4_40 : checked lookup 4 ⟨40,by decide +kernel⟩ :=
  checked_from_parts lookup 4 point4_40 _ full4_40 (by decide +kernel)

end Sic4.Anchor.Measure
