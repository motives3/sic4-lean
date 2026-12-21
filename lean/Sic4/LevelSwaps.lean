import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local steps in the reduction from reflections to transpositions. -/
namespace Sic4.LevelSwaps

variable {K : Type*} [Field K]

/-- Distinct, noncomplementary levels can be separated by the
two weighted orthogonality relations. -/
theorem separate {d e a b : K} (h : d ≠ e) (hp : 1+d*e ≠ 0)
    (hu : e*a+d*b=0) (hv : (e^2-1)*a+(d^2-1)*b=0) : a=0 ∧ b=0 := by
  have hn := mul_ne_zero (sub_ne_zero.mpr h) hp
  constructor
  · exact (mul_eq_zero.mp (show (d-e)*(1+d*e)*a=0 by
      linear_combination (d^2-1)*hu-d*hv)).resolve_left hn
  · exact (mul_eq_zero.mp (show (d-e)*(1+d*e)*b=0 by
      linear_combination e*hv-(e^2-1)*hu)).resolve_left hn

/-- Different scalings in the unchanged block force alternating orthogonality. -/
theorem scales {a b x y : K} (hd : a ≠ b)
    (h : a^2*x+b^2*y=a*b*(x+y)) : a*x=b*y := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (a-b)*(a*x-b*y)=0 by
    linear_combination h)).resolve_left (sub_ne_zero.mpr hd)

/-- The discriminant of the cross-pair quadratic in its first input. -/
theorem discriminant (b : K) :
    (2*(1+b)*(1-b)+b)^2-4*(1-b)^2*(1+b)^2=b*(4+b-4*b^2) := by
  ring

variable [CharP K 3]

/-- Odd determinant of a block invariant under two simultaneous swaps. -/
theorem opposite_signs {x y : K} (h : (x-y)^2=2*x*y) : x+y=0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  apply sq_eq_zero_iff.mp
  linear_combination h + (2*x*y)*h3

/-- Under simultaneous reversal the alternating pairing loses both
single-sign terms when its constant term is nonzero. -/
theorem both_signs {k x y : K} (hk : k ≠ 0)
    (h : (k+x+y)^2=(k-x-y)^2) (g : (k+x-y)^2=(k-x+y)^2) : x=0 ∧ y=0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  constructor
  · exact (mul_eq_zero.mp (show k*x=0 by
      linear_combination -h - g + (3*k*x)*h3)).resolve_left hk
  · exact (mul_eq_zero.mp (show k*y=0 by
      linear_combination -h + g + (3*k*y)*h3)).resolve_left hk

/-- The two parallel-difference equations at an outside label. -/
theorem outside {a c r m d : K}
    (h : (a+c*(m+d))*(a+r*(-m+d))=(a+c*(m-d))*(a+r*(-m-d))) :
    a*(c+r)*d=0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination -h + (a*(c+r)*d)*h3

end Sic4.LevelSwaps
