import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The change of variables in the eleven-pair elimination. -/

namespace Sic4.Marked

variable {K : Type*} [Field K] {α β γ S g : K}

/-- Multiplication of the outer equation by S and by g² gives the
two cubic identities. The coefficient β is allowed to vanish. -/
theorem descent (hα : α ≠ 0) (hS : S ≠ 0)
    (h : α * S ^ 2 + β * S * g ^ 2 + γ * g = 0) :
    let v := g * S
    let u := β * v + γ
    u ≠ 0 ∧ α * S ^ 3 + v * u = 0 ∧ u * g ^ 3 + α * v ^ 2 = 0 := by
  dsimp only
  have h₁ : α * S ^ 3 + g * S * (β * (g * S) + γ) = 0 := by
    linear_combination S * h
  have h₂ : (β * (g * S) + γ) * g ^ 3 + α * (g * S) ^ 2 = 0 := by
    linear_combination g ^ 2 * h
  refine ⟨?_, h₁, h₂⟩
  intro h0
  rw [h0, mul_zero, add_zero] at h₁
  exact (mul_ne_zero hα (pow_ne_zero 3 hS)) h₁

/-- All factors involving v or u that are divided out or excluded in
the descent are nonzero. The last two use characteristic three. -/
theorem descent_units [CharP K 3] (hα : α ≠ 0) (hS : S ≠ 0) (hg : g ≠ 0)
    (hs1 : S ≠ 1) (hg1 : g ≠ 1) (hv1 : g * S ≠ 1)
    (h : α * S ^ 2 + β * S * g ^ 2 + γ * g = 0) :
    let v := g * S
    let u := β * v + γ
    v * α * u * (v - 1) * (v * u + α) * (v ^ 2 * α + u) ≠ 0 := by
  let v := g * S
  let u := β * v + γ
  obtain ⟨hu, h₁, h₂⟩ := descent hα hS h
  have hc : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hf (a : K) : (1 - a) ^ 3 = 1 - a ^ 3 := by
    linear_combination (a ^ 2 - a) * hc
  have e₁ : v * u + α = α * (1 - S) ^ 3 := by
    rw [hf]
    change α * S ^ 3 + v * u = 0 at h₁
    linear_combination h₁
  have e₂ : v ^ 2 * α + u = u * (1 - g) ^ 3 := by
    rw [hf]
    change u * g ^ 3 + α * v ^ 2 = 0 at h₂
    linear_combination h₂
  change v * α * u * (v - 1) * (v * u + α) * (v ^ 2 * α + u) ≠ 0
  rw [e₁, e₂]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hg hS) hα) hu) (sub_ne_zero.mpr hv1))
    (mul_ne_zero hα (pow_ne_zero 3 (sub_ne_zero.mpr hs1.symm))))
    (mul_ne_zero hu (pow_ne_zero 3 (sub_ne_zero.mpr hg1.symm)))

end Sic4.Marked
