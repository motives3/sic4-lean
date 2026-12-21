import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A collision among six potential levels from the four signed moments. -/
namespace Sic4.FiveDoubles
variable {K : Type*} [Field K]

def pairs (b c d e f : K) : K :=
  b*(c+d+e+f) + c*(d+e+f) + d*(e+f) + e*f

/-- The first two moments determine the pair sum, also for signed
reciprocal moments by taking r = -1. -/
theorem sum_pairs {a r b c d e f : K} (two : (2 : K) ≠ 0)
    (h : b+c+d+e+f = a+r)
    (k : b^2+c^2+d^2+e^2+f^2 = a^2+r^2) :
    pairs b c d e f = a*r := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 2 * (pairs b c d e f - a*r) = 0 by
    unfold pairs
    linear_combination (b+c+d+e+f+a+r)*h - k)).resolve_left two

/-- Split the evaluation of the monic quintic into ordinary and
reciprocal elementary symmetric functions. -/
theorem evaluation (a : K) {b c d e f : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    (a-b)*(a-c)*(a-d)*(a-e)*(a-f) =
    a^5-a^4*(b+c+d+e+f)+a^3*pairs b c d e f -
      b*c*d*e*f*(a^2*pairs b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ -
        a*(b⁻¹+c⁻¹+d⁻¹+e⁻¹+f⁻¹)+1) := by
  unfold pairs
  field_simp
  ring

/-- One positive and five negative nonzero field elements satisfying
the four edge moments must overlap. No pairwise distinctness or
finite-field restriction is imposed. -/
theorem collision {a b c d e f : K} (two : (2 : K) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : b+c+d+e+f = a+1)
    (k : b^2+c^2+d^2+e^2+f^2 = a^2+1)
    (p : b⁻¹+c⁻¹+d⁻¹+e⁻¹+f⁻¹ = a⁻¹-1)
    (q : (b⁻¹)^2+(c⁻¹)^2+(d⁻¹)^2+(e⁻¹)^2+(f⁻¹)^2 = (a⁻¹)^2+1) :
    a = b ∨ a = c ∨ a = d ∨ a = e ∨ a = f := by
  have e₂ := sum_pairs two h (by simpa using k)
  have e₂' := sum_pairs (a := a⁻¹) (r := -1) (b := b⁻¹) (c := c⁻¹)
    (d := d⁻¹) (e := e⁻¹) (f := f⁻¹) two (by simpa only [sub_eq_add_neg] using p) (by simpa using q)
  have H := evaluation a hb hc hd he hf
  rw [h, p, e₂, e₂'] at H
  have prod : (a-b)*(a-c)*(a-d)*(a-e)*(a-f) = 0 := by
    rw [H]
    field_simp
    ring
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using prod

end Sic4.FiveDoubles
