import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A scalar obstruction at two complementary pairs of levels. -/

namespace Sic4.SixLevels
variable {K : Type*} [Field K] [CharP K 3]

def C (p : K) := p^8+p^7-p^6+p^5-p^4-p^2-p-1
def revC (p : K) := -p^8-p^7-p^6-p^4+p^3-p^2+p+1

/-- Two quartets have product p, sum s. The singletons have sum S
and product P. The last equation is the transformed sum equation. -/
theorem moment_polynomial {p s S P : K}
    (hs : (p-1)*s = 1+p^2) (hS : S = -(p-1)^2-1-s)
    (hP : P = -p^2+(p-1)^2+1-p-s*S)
    (hr : P*(p^3-p^2-p-1) = p^2*(p-1)*S) : C p = 0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have f : 1-p^3-p^2-p = (p-1)*S := by
    linear_combination -(p-1) * hS + hs + (-p^2+p) * h3
  have g : p^5+p^4-p^3-p^2+1 = (p-1)^2*P := by
    linear_combination -(p-1)^2 * hP - (1+p^2) * f + (p-1)*S * hs +
      (-3*p^2+2*p) * h3
  unfold C
  linear_combination (p^3-p^2-p-1)*g + (p-1)^2*hr - p^2*(p-1)^2*f +
    (p^6+p^5-2*p^3)*h3

/-- Bezout certificate for the polynomial and its reciprocal. -/
theorem incompatible {p : K} (h : C p = 0) (k : revC p = 0) : False := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  unfold C at h
  unfold revC at k
  apply one_ne_zero (α := K)
  linear_combination (p^7+p^5+p^4-p^2+p)*h + (p^7-p^5+p^4+p^3+p^2+1)*k -
    (p^12-p^11-p^10-p^9-p^8-p^7-p^6-p^5+p^3)*h3

/-- The factor left by comparing the two signs at a double level. -/
theorem two_signs {c k n t v g : K} (hn : n ≠ 0)
    (h : c^2+2*c*(k*t-n*v)+g = 0)
    (h' : c^2+2*c*(k*t+n*v)+g = 0) : c*v = 0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  apply (mul_eq_zero.mp (show n * (c*v) = 0 by
    linear_combination h' - h - n*c*v*h3)).resolve_left hn

omit [CharP K 3] in
/-- Reversal uses only that the new parameter is reciprocal to the old one. -/
theorem reciprocal {p r : K} (hr : p*r = 1) (h : C r = 0) : revC p = 0 := by
  have eq (n : ℕ) : (p*r)^n = 1 := by rw [hr, one_pow]
  unfold C at h
  unfold revC
  linear_combination p^8*h - eq 8 - p*eq 7 + p^2*eq 6 - p^3*eq 5 +
    p^4*eq 4 + p^6*eq 2 + p^7*eq 1

end Sic4.SixLevels
