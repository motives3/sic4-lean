import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local reductions for the ranks of seven pairs and the projection difference. -/
namespace Sic4.PairedRanks

variable {K : Type*} [Field K]

/-- A nonzero off-diagonal coefficient cannot vanish at two different
ratios in the last chain block. -/
theorem two_ratios {c z x y : K} (h : x ≠ y)
    (hx : c+z*x=0) (hy : c+z*y=0) : z=0 := by
  exact (mul_eq_zero.mp (show z*(x-y)=0 by linear_combination hx-hy)).resolve_right
    (sub_ne_zero.mpr h)

/-- The two sign equations force equal squares at noncomplementary levels. -/
theorem sign_square {r s a b : K} (ha : a ≠ 0)
    (h : r*a=s*b) (k : s*a=r*b) : r^2=s^2 := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show a*(r^2-s^2)=0 by
    linear_combination r*h-s*k)).resolve_left ha

/-- Two-by-two compression of the three weighted quadratic moments. -/
theorem trace_compression {a b c d e f t : K}
    (h : t=a*d+2*b*e+c*f) :
    t*a-(a*a*d+2*a*b*e+b*b*f)=(a*c-b^2)*f ∧
    t*b-(a*b*d+(a*c+b^2)*e+b*c*f)=-(a*c-b^2)*e ∧
    t*c-(b*b*d+2*b*c*e+c*c*f)=(a*c-b^2)*d := by
  subst t
  exact ⟨by ring, by ring, by ring⟩

/-- Factorization of the determinant of the three moment equations. -/
theorem hankel (a b u v : K) :
    v*a^2*((-a*b)*(u*b^2)-a^4)
      - b^2*(b^2*(u*b^2)-a^2*(-a*b))
      + (-a*b)*(b^2*a^2-(-a*b)^2)
    = -(a^3+u*b^3)*(v*a^3+b^3) := by
  ring

variable [CharP K 3]

/-- Only use isometry on the diagonal of an invariant eigenspace. -/
theorem invariant_diagonal {d t : K} (h : d^2*t=t) (k : t+d^2*t=0) : t=0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination h - k + t*h3

/-- The level polynomial times the inverse-derivative correction. -/
theorem inverse_derivative (x u v c : K) :
    ((u+v)^2-((u+v)*x^3+c+u*(u+v))*(1-x))*(x^6+u*x^3+c)
       - c*(c+v^2-u^2) =
    (c+u^2+u*v+x^3*(u+v))*(x^7-x^6+u*x^4+v*x^3+c*x+c) := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (-c^2-c*(u+v)*x^3)*h3

/-- The determinant pencil cannot vanish identically if uv differs from one. -/
theorem pencil (u v t : K) :
    v*t*(u*(1+t)-t^2)-(1+t)*((1+t)^2*u-t)+(1+t)*t-1
    = -(1+u)+(u*v-1)*(t+t^2)-(u+v)*t^3 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (1-u)*(t^2+t)*h3

/-- The two roots of the quadratic numerator cannot give the three trace moments. -/
theorem geometric_moments {a r t : K} (ha : a ≠ 0)
    (hx : r^2*t=a) (hy : r*t= -a) (hz : t= -a) : False := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hn : t ≠ 0 := hz ▸ neg_ne_zero.mpr ha
  have h : r=1 := sub_eq_zero.mp ((mul_eq_zero.mp (show (r-1)*t=0 by
    linear_combination hy-hz)).resolve_right hn)
  subst r
  apply ha
  linear_combination hx - hz + a*h3

/-- The middle coefficient of a cube times a linear form vanishes. -/
theorem missing_middle (a b c d : K) : 3*a*b^2*c+3*a^2*b*d=0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [h3]
  ring

/-- Two complementary levels with a common direction force a fourth root of unity. -/
theorem paired_root {a b : K} (h : (a-1)*b=a+1)
    (k : (a^2-a-1)*(b^2-b-1) = -a*b) : a^2= -1 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hsq : (a^2+1)^2=0 := by
    linear_combination (3*a^2-3*a+b*(a^3-2*a^2+1)-2)*h -
      (a-1)^2*k + (2*a^3-2*a)*h3
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)

/-- The within-pair ratio gives a repeated root even without assuming that
either residual row on the opposite side is proportional. -/
theorem paired_ratio {a r : K} (ha : a^2= -1)
    (h : ((a-1)-(1+a)*r)*((a-1)*r-(1+a))= -r) : r= -1 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hsq : (r+1)^2=0 := by
    linear_combination -h + (-r^2+2*r-1)*ha + (r^2+r+1)*h3
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)

end Sic4.PairedRanks
