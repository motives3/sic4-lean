import Sic4.StarConjugate
import Sic4.StarTwist
import Sic4.StarRelax
import Sic4.StarBalance

/-! The reciprocal equations alone cannot yield the binary equation at
the chosen positive root. The witness below violates a physical bound. -/

noncomputable section
namespace Sic4.Link

private theorem guard (z : ℂ) (bad : z.re < -3) :
    z * (z - (mass : ℂ)) ≠ 0 ∧ ∀ r : ℝ, -3 < r → z ≠ (r : ℂ) := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with e|e
    · rw [e,Complex.zero_re] at bad
      linarith
    · rw [sub_eq_zero.mp e,Complex.ofReal_re] at bad
      linarith [mass_pos]
  · intro r hr eq
    rw [eq,Complex.ofReal_re] at bad
    exact (lt_asymm hr bad)

/-- A single array works for all off-diagonal entries. -/
theorem reciprocal_obstruction :
    ∃ R : Reciprocal ℂ (1/5), ∀ a b, a ≠ b →
      (polyWeight R.gram a b).re < -3 ∧
      polyWeight R.gram a b * (polyWeight R.gram a b - (mass : ℂ)) ≠ 0 ∧
      ∀ S : SIC, polyWeight R.gram a b ≠ (weight S a b : ℂ) := by
  obtain ⟨σ,neg⟩ := flip_exists
  let R := twist σ standard.reciprocal
  refine ⟨R,fun a b ab => ?_⟩
  have bad : (polyWeight R.gram a b).re < -3 := by
    rw [show R.gram = _ from twist_entries σ standard,twist_weight σ neg a b ab]
    have bound : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    split <;> norm_num [Complex.mul_re]
    linarith
  have h := guard _ bad
  exact ⟨bad,h.1,fun S => h.2 _ (physical_bound S a b ab)⟩

end Sic4.Link
