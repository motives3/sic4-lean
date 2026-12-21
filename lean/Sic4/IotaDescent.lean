import Sic4.FlipPower

/-! Squaring a field embedding lowers the order of its phase ratios
when the fourth roots of unity are fixed. -/
namespace Sic4.SIC

private theorem fixed_fourth (σ : ℂ →+* ℂ) (fix : σ Complex.I = Complex.I)
    (z : ℂ) (h : z ^ 4 = 1) : σ z = z := by
  rw [show 4 = (2 : ℕ) * 2 from rfl, pow_mul] at h
  rcases sq_eq_one_iff.mp h with e|e
  · rcases sq_eq_one_iff.mp e with rfl|rfl <;> simp
  rw [← Complex.I_sq] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl <;> simp [fix]

/-- At every stage, one quarter of the common exponent gives fourth roots.
The next embedding squares those roots even when it moves primitive
sixteenth roots. -/
theorem iota_power_descent (F : Subfield ℂ) (root : Complex.I ∈ F)
    {α : Type} (p : α → ℂ) (nz : ∀ i, p i ≠ 0) (power : ∀ i, p i ^ 16 ∈ F)
    (cancel : ∀ σ : ℂ →+* ℂ, (∀ x ∈ F, σ x = x) →
      (∀ i, σ (p i) = p i ∨ σ (p i) = -p i) → ∀ i, σ (p i) = p i)
    (σ : ℂ →+* ℂ) (fixed : ∀ x ∈ F, σ x = x) : ∀ i, σ (p i) = p i := by
  have descend (n : ℕ) (τ : ℂ →+* ℂ) (fix : ∀ x ∈ F, τ x = x)
      (bound : ∀ i, (τ (p i) / p i) ^ (2 ^ (n + 1)) = 1) : ∀ i, τ (p i) = p i := by
    induction n generalizing τ with
    | zero =>
      apply cancel τ fix
      intro i
      rcases sq_eq_one_iff.mp (bound i) with h|h
      · exact Or.inl ((div_eq_one_iff_eq (nz i)).mp h)
      · exact Or.inr (by simpa only [neg_one_mul] using (div_eq_iff (nz i)).mp h)
    | succ k ih =>
      have step (i : α) : ((τ.comp τ) (p i) / p i) ^ (2 ^ k) =
          (τ (p i) / p i) ^ (2 ^ (k + 1)) := by
        let z := τ (p i) / p i
        have h : (z ^ (2 ^ k)) ^ 4 = 1 := by
          rw [← pow_mul, show 4 = (2 : ℕ) ^ 2 from rfl, ← pow_add]
          exact bound i
        have e := fixed_fourth τ (fix _ root) _ h
        have factor : (τ.comp τ) (p i) / p i = τ z * z := by
          unfold z
          rw [map_div₀,RingHom.comp_apply,div_mul_div_cancel₀ ((map_ne_zero τ).mpr (nz i))]
        change _ = z ^ (2 ^ (k + 1))
        rw [factor, mul_pow, ← map_pow, e, pow_succ 2 k, pow_mul, sq]
      have twice : ∀ i, (τ.comp τ) (p i) = p i := by
        apply ih (τ.comp τ)
        · intro x hx
          rw [RingHom.comp_apply, fix x hx, fix x hx]
        · intro i
          rw [pow_succ 2 k, pow_mul, step, ← pow_mul, ← pow_succ]
          exact bound i
      apply ih τ fix
      intro i
      rw [← step, twice, div_self (nz i), one_pow]
  apply descend 3 σ fixed
  intro i
  change (σ (p i) / p i) ^ 16 = 1
  rw [div_pow, ← map_pow, fixed _ (power i), div_self (pow_ne_zero _ (nz i))]

end Sic4.SIC
