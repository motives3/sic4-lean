import Sic4.AnchorMeasureDigits
import Sic4.AnchorMeasureFormula
import Mathlib.Tactic.Eval

namespace Sic4.Anchor.Measure
open Data
set_option exponentiation.threshold 800
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def quick (t : ℕ) :=
  let z := rowNumber t
  let row := Data.decode z
  (if z%2 = 0 then (2:ℤ)^80 else 2703240312412959446656825) *
    ((4320 / row.den : ℕ) : ℤ) * folded param416 z

private theorem root (p x : ℕ) (hl : x^2 ≤ p * 2^160) (hu : p*2^160 < (x+1)^2) :
    q80 p = (x : ℤ) := by
  apply congrArg Nat.cast
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hu)) (Nat.le_sqrt'.mpr hl)

theorem quick_eq (t : ℕ) : quick t = code param416 t := by
  have one : q80 1 = 2^80 := (root 1 (2^80) (by decide +kernel) (by decide +kernel)).trans (by norm_num)
  have five : q80 5 = 2703240312412959446656825 :=
    (root 5 2703240312412959446656825 (by decide +kernel) (by decide +kernel)).trans (by norm_num)
  simp only [code,quick,Data.decode]
  split <;> simp only [one,five]

end Sic4.Anchor.Measure
