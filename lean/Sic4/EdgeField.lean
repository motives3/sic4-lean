import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nullity transfer in the seven-level case and the last quadratic roots. -/
namespace Sic4.EdgeField

variable {K : Type*} [Field K]

/-- Passing between the four-dimensional residual space and the three
singleton coordinates, without imposing independence on the singletons. -/
theorem rank_transfer {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (dimV : Module.finrank K V = 4) (dimW : Module.finrank K W = 3)
    {c : K} (hc : c ≠ 0) (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (small : Module.finrank K (LinearMap.range (c • LinearMap.id + g.comp f)) ≤ 2) :
    Module.finrank K (LinearMap.range (c • LinearMap.id + f.comp g)) ≤ 1 := by
  let T : V →ₗ[K] V := c • LinearMap.id + g.comp f
  let S : W →ₗ[K] W := c • LinearMap.id + f.comp g
  have zero (x : LinearMap.ker T) : c • x.val + g (f x.val) = 0 := x.property
  let j : LinearMap.ker T →ₗ[K] LinearMap.ker S :=
    (f.comp (LinearMap.ker T).subtype).codRestrict (LinearMap.ker S) (by
      intro x
      change c • f x.val + f (g (f x.val)) = 0
      rw [← map_smul, ← map_add, zero x, map_zero])
  have hi : Function.Injective j := by
    intro x y he
    have e : f x.val = f y.val := congrArg (fun z : LinearMap.ker S => z.val) he
    have t := zero x
    rw [e] at t
    have h : c • (x.val - y.val) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact add_right_cancel (t.trans (zero y).symm)
    exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hc))
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have d := T.finrank_range_add_finrank_ker
  have e := S.finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.range T) ≤ 2 at small
  change Module.finrank K (LinearMap.range S) ≤ 1
  omega

/-- On the selected pair, the diagonal product is the square of
the known off-diagonal shift. -/
theorem singleton_choice {s t a b : K} (det : (s+t)^2 = a*b)
    (shift : t^2 = a*b) (h3 : (3 : K) = 0) : s = 0 ∨ s = t := by
  have h : s*(s-t) = 0 := by
    linear_combination det - shift - s*t*h3
  simpa only [mul_eq_zero, sub_eq_zero] using h

/-- A square discriminant in the smaller field recovers either root.
This form avoids assuming the ambient field is finite. -/
theorem split_skew {u v w : K} (h : (u-v)^2 = w^2) :
    u - v = w ∨ u - v = -w := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- With opposite triangle traces x and -1/x, the sum is twice
the real part before reduction. If its square is fixed by cubing,
then the reduced triangle trace lies in the nine-element field. -/
theorem square_trace {x s : K} (h3 : (3 : K) = 0) (hx : x*s = x^2-1)
    (hs : (s^2)^3 = s^2) : x^9 = x := by
  have t : (x^2-1)^6 - x^4*(x^2-1)^2 = 0 := by
    rw [← hx]
    linear_combination x^6 * hs
  have f : (x^8-1)*(x^4-1) = 0 := by
    linear_combination t + (2*x^10-5*x^8+6*x^6-5*x^4+2*x^2)*h3
  rcases mul_eq_zero.mp f with h|h
  · linear_combination x*h
  · linear_combination x*(x^4+1)*h

end Sic4.EdgeField
