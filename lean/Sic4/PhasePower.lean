import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-! Descent for a collection of phases with sixteenth powers in a subfield. -/

namespace Sic4.SIC

theorem phase_algebraic (F : Subfield ℂ) (z : ℂ) (h : z ^ 16 ∈ F) : IsAlgebraic F z := by
  apply IsAlgebraic.of_pow (n := 16) (by decide)
  exact isAlgebraic_algebraMap (R := F) (A := ℂ) ⟨z ^ 16, h⟩

/-- Squaring an endomorphism squares all its phase ratios simultaneously.
The sign test then descends from the last squaring to the original map. -/
theorem phase_power_descent (F : Subfield ℂ) (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    {I : Type} (p : I → ℂ) (nz : ∀ i, p i ≠ 0) (power : ∀ i, p i ^ 16 ∈ F)
    (cancel : ∀ σ : ℂ →+* ℂ, (∀ x ∈ F, σ x = x) →
      (∀ i, σ (p i) = p i ∨ σ (p i) = -p i) → ∀ i, σ (p i) = p i)
    (σ : ℂ →+* ℂ) (fixed : ∀ x ∈ F, σ x = x) : ∀ i, σ (p i) = p i := by
  have root (τ : ℂ →+* ℂ) (fix : ∀ x ∈ F, τ x = x) (i : I) :
      (τ (p i) / p i) ^ 16 = 1 := by
    rw [div_pow, ← map_pow, fix _ (power i), div_self (pow_ne_zero _ (nz i))]
  have descend (n : ℕ) (τ : ℂ →+* ℂ) (fix : ∀ x ∈ F, τ x = x)
      (bound : ∀ i, (τ (p i) / p i) ^ (2 ^ n) = 1) : ∀ i, τ (p i) = p i := by
    induction n generalizing τ with
    | zero =>
      intro i
      exact (div_eq_one_iff_eq (nz i)).mp (by simpa only [pow_zero, pow_one] using bound i)
    | succ n ih =>
      have square (i : I) : (τ.comp τ) (p i) / p i = (τ (p i) / p i) ^ 2 := by
        have e := fix _ (roots _ (root τ fix i))
        rw [map_div₀] at e
        rw [sq, RingHom.comp_apply, ← div_mul_div_cancel₀ ((map_ne_zero τ).mpr (nz i)), e]
      have twice : ∀ i, (τ.comp τ) (p i) = p i := by
        apply ih (τ.comp τ)
        · intro x hx
          rw [RingHom.comp_apply, fix x hx, fix x hx]
        · intro i
          rw [square, ← pow_mul, ← pow_succ']
          exact bound i
      apply cancel τ fix
      intro i
      have e : (τ (p i) / p i) ^ 2 = 1 := by
        rw [← square, twice, div_self (nz i)]
      rcases sq_eq_one_iff.mp e with h | h
      · exact Or.inl ((div_eq_one_iff_eq (nz i)).mp h)
      · exact Or.inr (by simpa only [neg_one_mul] using (div_eq_iff (nz i)).mp h)
  exact descend 4 σ fixed (root σ fixed)

end Sic4.SIC
