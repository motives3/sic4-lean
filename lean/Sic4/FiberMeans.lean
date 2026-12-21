import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-! A constraint on fiber means, from the diagonal equations alone. -/

namespace Sic4.Marked

variable {K I : Type*} [Field K] [Fintype I]

/-- A zero-sum weight on a pair evaluates a product by the two means. -/
theorem pair_product (d x₁ x₂ y₁ y₂ X Y : K)
    (hx : X + X = x₁ + x₂) (hy : Y + Y = y₁ + y₂)
    (h2 : (2 : K) ≠ 0) :
    d * (x₁ * y₁ - x₂ * y₂) = X * (d * (y₁ - y₂)) + Y * (d * (x₁ - x₂)) := by
  apply mul_left_cancel₀ h2
  linear_combination -d * (y₁ - y₂) * hx - d * (x₁ - x₂) * hy

/-- An affine dependence is a nonzero vector annihilating the three
evaluation columns. -/
def annihilatesAffine (u v w : I → K) : Prop :=
  (∑ i, w i) = 0 ∧ (∑ i, u i * w i) = 0 ∧ (∑ i, v i * w i) = 0

/-- The obstructions to affine independence use only the indicated sums.
Here S, Y, Z, H are fiber sums weighted by f of x+Y, Y, c, h respectively.
The symbols b, m, n stand for the unweighted means of Y, x+Y, c. -/
theorem fiber_dependence (u v S Y Z H b m n : I → K) {a C : K} (ha : a ≠ 0)
    (hs : annihilatesAffine u v S)
    (hy : ∑ i, Y i = a) (hh : ∑ i, u i * H i = C)
    (hz : ∑ i, v i * Z i = C) (hz₀ : ∑ i, Z i = 0)
    (hz₁ : ∑ i, u i * Z i = 0)
    (diag : ∀ i, a * (u i * H i + v i * Z i) + b i * S i - C * Y i = 0)
    (mixed : ∑ i, (n i * S i + m i * Z i) ≠ 0) :
    ∃ w : I → K, w ≠ 0 ∧ annihilatesAffine u v w := by
  by_cases h : S = 0
  · subst S
    have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => diag i)
    simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib, hh, hz, hy, Finset.sum_const_zero] at sum
    have ac : a * C = 0 := by linear_combination sum
    have hc := (mul_eq_zero.mp ac).resolve_left ha
    refine ⟨Z, ?_, hz₀, hz₁, hz.trans hc⟩
    intro hZ
    subst Z
    simp at mixed
  · exact ⟨S, h, hs⟩

end Sic4.Marked
