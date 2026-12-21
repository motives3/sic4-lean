import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-! Local algebra for comparing two completions of the outer coordinates. -/

namespace Sic4.Marked

variable {K : Type*} [Field K]

/-- Opposite entries divided by their endpoint factors can only be
unchanged or exchanged. This implication also covers a repeated root. -/
theorem normalized_switch {x y s t : K}
    (h : (x + t - s) * (y + s - t) = x * y) (hst : s ≠ t) :
    x - y = s - t := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s - t) * (x - y - (s - t)) = 0 by
    linear_combination h)).resolve_left
  exact sub_ne_zero.mpr hst

/-- After coalescing equal parameters, consecutive positive moments
are sufficient even without the zeroth moment, away from zero. -/
theorem positive_moments {n : ℕ} {z w : Fin n → K}
    (hz : Function.Injective z) (hne : ∀ i, z i ≠ 0)
    (h : ∀ j : Fin n, (∑ i, w i * z i ^ (j.val + 1)) = 0) : w = 0 := by
  have hw : (fun i => w i * z i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz
    intro j
    simp only [pow_succ', ← mul_assoc] at h
    exact h j
  funext i
  exact (mul_eq_zero.mp (congrFun hw i)).resolve_right (hne i)

/-- The coefficient of a single exceptional parameter is neither 0 nor
-1. Equal second and sixth power identities then force it to be 1. -/
theorem singleton_coefficient {a b c μ t : K}
    (hca : c ≠ a) (hcb : c ≠ b) (ht : t ≠ 0)
    (h : μ * (a - b) = b - c) (hm : (μ * t ^ 2) ^ 3 = μ * t ^ 6) :
    μ = 1 := by
  have nz : μ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact hcb (sub_eq_zero.mp h.symm).symm
  have np : μ + 1 ≠ 0 := by
    intro h0
    apply hca
    linear_combination h - (a - b) * h0
  have eq : μ * (μ + 1) * (μ - 1) * t ^ 6 = 0 := by linear_combination hm
  have ne := mul_ne_zero nz np
  have h1 := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero 6 ht)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ne)

end Sic4.Marked
