import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point4_8 : Fin (Pivots.extra 4) := ⟨8,by decide +kernel⟩
private def summand4_8 := stripe lookup 4 point4_8

private def pieces4_8 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,2)
    ] : List (ℕ × ℕ)).map fun u => partSum summand4_8 u.1 u.2)

private def piece4_8 (j : ℕ) := pieces4_8.getD j 0

private theorem slice4_8_0 : partSum summand4_8 0 59 = piece4_8 0 := by
  decide +kernel

private theorem slice4_8_1 : partSum summand4_8 59 25 = piece4_8 1 := by
  decide +kernel

private theorem slice4_8_2 : partSum summand4_8 84 19 = piece4_8 2 := by
  decide +kernel

private theorem slice4_8_3 : partSum summand4_8 103 16 = piece4_8 3 := by
  decide +kernel

private theorem slice4_8_4 : partSum summand4_8 119 2 = piece4_8 4 := by
  decide +kernel

private theorem full4_8 : partSum summand4_8 0 121 =
    piece4_8 0 + piece4_8 1 + piece4_8 2 + piece4_8 3 + piece4_8 4 := by
  have t1 := append summand4_8 59 25 _ _ slice4_8_0 slice4_8_1
  have t2 := append summand4_8 84 19 _ _ t1 slice4_8_2
  have t3 := append summand4_8 103 16 _ _ t2 slice4_8_3
  have t4 := append summand4_8 119 2 _ _ t3 slice4_8_4
  exact t4

theorem column4_8 : checked lookup 4 ⟨8,by decide +kernel⟩ :=
  checked_from_parts lookup 4 point4_8 _ full4_8 (by decide +kernel)

end Sic4.Anchor.Measure
