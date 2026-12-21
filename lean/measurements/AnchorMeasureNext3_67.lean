import Sic4.AnchorMeasureChain
import Mathlib.Tactic.Eval

/-! The kernel checks the subtotals separately so that the reduction
of one interval does not retain every large intermediate product. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private def point3_67 : Fin (Pivots.extra 3) := ⟨67,by decide +kernel⟩
private def summand3_67 := stripe lookup 3 point3_67

private def pieces3_67 : List ℤ := eval% (([
    (0,59),(59,25),(84,19),(103,16),(119,14),(133,12),(145,11)
    ] : List (ℕ × ℕ)).map fun u => partSum summand3_67 u.1 u.2)

private def piece3_67 (j : ℕ) := pieces3_67.getD j 0

private theorem slice3_67_0 : partSum summand3_67 0 59 = piece3_67 0 := by
  decide +kernel

private theorem slice3_67_1 : partSum summand3_67 59 25 = piece3_67 1 := by
  decide +kernel

private theorem slice3_67_2 : partSum summand3_67 84 19 = piece3_67 2 := by
  decide +kernel

private theorem slice3_67_3 : partSum summand3_67 103 16 = piece3_67 3 := by
  decide +kernel

private theorem slice3_67_4 : partSum summand3_67 119 14 = piece3_67 4 := by
  decide +kernel

private theorem slice3_67_5 : partSum summand3_67 133 12 = piece3_67 5 := by
  decide +kernel

private theorem slice3_67_6 : partSum summand3_67 145 11 = piece3_67 6 := by
  decide +kernel

private theorem full3_67 : partSum summand3_67 0 156 =
    piece3_67 0 + piece3_67 1 + piece3_67 2 + piece3_67 3 + piece3_67 4 + piece3_67 5 + piece3_67 6 := by
  have t1 := append summand3_67 59 25 _ _ slice3_67_0 slice3_67_1
  have t2 := append summand3_67 84 19 _ _ t1 slice3_67_2
  have t3 := append summand3_67 103 16 _ _ t2 slice3_67_3
  have t4 := append summand3_67 119 14 _ _ t3 slice3_67_4
  have t5 := append summand3_67 133 12 _ _ t4 slice3_67_5
  have t6 := append summand3_67 145 11 _ _ t5 slice3_67_6
  exact t6

theorem column3_67 : checked lookup 3 ⟨67,by decide +kernel⟩ :=
  checked_from_parts lookup 3 point3_67 _ full3_67 (by decide +kernel)

end Sic4.Anchor.Measure
