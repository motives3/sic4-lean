import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two singleton levels in the edge spectrum argument. -/

namespace Sic4.EdgeLevels

variable {K : Type*} [Field K] [CharP K 3]

/-- At opposite singleton levels the internal product forces a square
root of minus one to equal the square of the residual diagonal. -/
theorem singleton_phase {c p : K} (hc : c^2 = -1) (hp : (p * (1+c))^2 = 1) :
    p^2 = c := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h : (1+c)^2 = -c := by
    linear_combination hc + c * h3
  have hh : c * (1+c)^2 = 1 := by
    linear_combination c * h - hc
  linear_combination c * hp - p^2 * hh

/-- An integral Bezout identity, with the multiple of three explicit. -/
theorem incompatible_levels (x : K) :
    (-x^6 + x^5 + x^4 - x^3 - x^2 + x + 1) *
        (x^5 * (x-1)^2 - (x+1)^2 * (x^2-x-1)^2) +
      (x^5 + x^3 - 1) * ((x^2-x-1)^4 + x^4) = 1 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (-x^10 + x^9 + 4*x^8 - x^7 - 7*x^6 - x^5 + 7*x^4 +
    4*x^3 - 3*x^2 - 3*x - 1) * h3

/-- The five distinct levels branch cannot satisfy the equations
of its two singleton labels. No division is used. -/
theorem five_level_exclusion {x c p : K} (hc : c^2 = -1)
    (hp : (p * (1+c))^2 = 1) (hd : x*p = x^2-x-1)
    (hx : x^3 * (x-1)^2 = c * (x+1)^2) : False := by
  have he := singleton_phase hc hp
  have hf : x^5 * (x-1)^2 - (x+1)^2 * (x^2-x-1)^2 = 0 := by
    rw [← hd]
    linear_combination x^2 * hx - x^2 * (x+1)^2 * he
  have hg : (x^2-x-1)^4 + x^4 = 0 := by
    rw [← hd]
    linear_combination x^4 * (p^2+c) * he + x^4 * hc
  have h := incompatible_levels x
  rw [hf, hg, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h

end Sic4.EdgeLevels
