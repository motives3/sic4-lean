import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local identities for the exclusion of two triples and four doubles. -/
namespace Sic4.DoubleReduction

variable {K : Type*} [Field K]

/-- The derivative calculation is written after clearing the inverse of x. -/
theorem derivative_product {x s d : K}
    (h : x^4-s*x^3-s*d*x+d = 0) :
    (x^2-1)*(x^3-s*d) = (s^2-1)*(x^2+d)*x := by
  linear_combination (s+x)*h

/-- The constant term remaining after interpolation forces a reciprocal
quartic. -/
theorem reciprocal_quartic {s d : K} (hs : s^2-1 ≠ 0) (hd : d ≠ 0)
    (h : (s^2-1)^2*(d^2-d) = 0) : d = 1 := by
  have t := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs)
  have e : d*(d-1) = 0 := by linear_combination t
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)

/-- Equal first and reciprocal differences force equal pair products. -/
theorem pair_products {x y a b : K} (hx : x ≠ 0)
    (h : x+y = 0) (k : x*b+y*a = 0) : a = b := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show x*(a-b) = 0 by linear_combination a*h - k)).resolve_left hx

/-- At a double the norm equation controls the *weighted* mean.
The leading factor δ must remain on the left. -/
theorem weighted_mean {d δ k m A L q : K} (hd : d ≠ 0)
    (hw : δ*k^2*(m*d*L) = 1-d^2)
    (hq : q = -k^2*(m*A*L)) : δ*q = A*(d-d⁻¹) := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d*(δ*q-A*(d-d⁻¹)) = 0 by
    linear_combination d*δ*hq - A*hw + A*(mul_inv_cancel₀ hd))).resolve_left hd

/-- The mixed coefficients vanish on an exceptional pair. -/
theorem exceptional {a b x y : K} (hne : a^2 ≠ b^2)
    (h : a*x+b*y=0) (k : a*y+b*x=0) : x=0 ∧ y=0 := by
  have e := sub_ne_zero.mpr hne
  constructor
  · exact (mul_eq_zero.mp (show (a^2-b^2)*x=0 by
      linear_combination a*h - b*k)).resolve_left e
  · exact (mul_eq_zero.mp (show (a^2-b^2)*y=0 by
      linear_combination a*k - b*h)).resolve_left e

/-- A nonzero matched value makes the determinant ratio minus one. -/
theorem negative_ratio {w : K} (h : w^2 = -1) :
    (1-w)^2 = -(1+w)^2 := by
  linear_combination 2*h

variable [CharP K 3]

/-- First polynomial certificate in the singular rank-two branch. -/
theorem bezout_one (t : K) :
    (t^8-t^4)*(-t^9+t^7-t^6-t^4+t^3+t^2-1) +
    (-t^8+t^7-t^6+t^5-t^4-t^3-t-1)*(-t^9-t^8+t^7-t^4-t^3-t^2+t-1) = 1 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (t^12+t^10+t^8-t^7+t^6+t^4+t^3)*h3

/-- Second polynomial certificate in the singular rank-two branch. -/
theorem bezout_two (t : K) :
    (-t^18-t^16+t^14+t^12-t^10-t^8-t^6+1)*(-t^18+t^16-t^12+t^10+t^8-t^6+t^2-1) +
    (t^16+t^14-t^8-t^2+1)*(-t^20+t^18+t^16+t^14-t^12-t^10-t^8+t^6+t^4+t^2-1) = 1 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (t^30+t^28-2*t^26-t^24+t^22+t^16-t^12+t^2-1)*h3

end Sic4.DoubleReduction
