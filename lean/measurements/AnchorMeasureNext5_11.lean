import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point5_11 : Fin (Pivots.extra 5) := ⟨11,by decide +kernel⟩
private def summand5_11 := stripe lookup 5 point5_11

private def pieces5_11 : List ℤ := eval% (([
    (0,59),(59,25)
    ] : List (ℕ × ℕ)).map fun u => partSum summand5_11 u.1 u.2)

private def piece5_11 (j : ℕ) := pieces5_11.getD j 0

private theorem slice5_11_0 : partSum summand5_11 0 59 = piece5_11 0 := by
  decide +kernel

private theorem slice5_11_1 : partSum summand5_11 59 25 = piece5_11 1 := by
  decide +kernel

private theorem full5_11 : partSum summand5_11 0 84 =
    piece5_11 0 + piece5_11 1 := by
  have t1 := append summand5_11 59 25 _ _ slice5_11_0 slice5_11_1
  exact t1

theorem column5_11 : checked lookup 5 ⟨11,by decide +kernel⟩ :=
  checked_from_parts lookup 5 point5_11 _ full5_11 (by decide +kernel)

end Sic4.Anchor.Measure
