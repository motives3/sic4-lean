import Sic4.Basic

/-! Comparing the two diagonal values of a symmetric cubic. -/
noncomputable section
namespace Sic4.Six
open Matrix
open scoped Matrix

/-- On the line through z in direction w the two evaluations differ by
a factor of t³. Extract the degree-three coefficient at six scalar values. -/
theorem cubic_compare (F : Vec → Vec → Vec → Vec → ℂ)
    (scale : ∀ a b c d z : Vec, (a ⬝ᵥ z) * F b c d z = (b ⬝ᵥ z) * F a c d z)
    (sym1 : ∀ a b c z, F a b c z = F b a c z)
    (sym2 : ∀ a b c z, F a b c z = F a c b z)
    (cubic : ∀ a b c z w : Vec, ∃ p q : ℂ, ∀ t : ℂ,
      F a b c (z + t • w) = F a b c z + t*p + t^2*q + t^3*F a b c w)
    (a b z w : Vec) (az : a ⬝ᵥ z = 1) (aw : a ⬝ᵥ w = 0)
    (bz : b ⬝ᵥ z = 0) (bw : b ⬝ᵥ w = 1) : F a a a z = F b b b w := by
  have step (t : ℂ) (c d : Vec) : F b c d (z + t • w) = t * F a c d (z + t • w) := by
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, az, aw, bz, bw,
      mul_zero, mul_one, add_zero, zero_add, one_mul] using scale a b c d (z + t • w)
  obtain ⟨p, q, first⟩ := cubic a a a z w
  obtain ⟨r, s, second⟩ := cubic b b b z w
  have identity (t : ℂ) :
      F b b b z + t*r + t^2*s + t^3*F b b b w =
      t^3 * (F a a a z + t*p + t^2*q + t^3*F a a a w) := by
    rw [← first, ← second, step, sym1 a b b, step, sym2 a a b, sym1 a b a, step]
    ring
  apply mul_left_cancel₀ (show (48 : ℂ) ≠ 0 by norm_num)
  linear_combination 13 * identity 1 - 13 * identity (-1) -
    8 * identity 2 + 8 * identity (-2) + identity 3 - identity (-3)

end Sic4.Six
