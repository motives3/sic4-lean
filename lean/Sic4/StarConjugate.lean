import Sic4.PhaseDescent
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Sqrt

/-! A complex field embedding exchanging the two roots of X² - 5. -/

namespace Sic4.Link

/-- This is an abstract field embedding. No compatibility with the complex
conjugation or with real inequalities is imposed. -/
theorem flip_exists : ∃ σ : ℂ →+* ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) := by
  let z : ℂ := Real.sqrt 5
  let F := (algebraMap ℚ ℂ).fieldRange
  have sq : z^2 = 5 := by
    unfold z
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have alg : IsAlgebraic F z := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [sq, ← map_ofNat (algebraMap F ℂ) 5]
    exact isAlgebraic_algebraMap 5
  by_contra hn
  have fix (σ : ℂ →+* ℂ) (_ : ∀ x ∈ F, σ x = x) : σ z = z := by
    have hs : (σ z)^2 = z^2 := by rw [← map_pow, sq, map_ofNat]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (fun e => hn ⟨σ,e⟩)
  obtain ⟨q,hq⟩ := RingHom.mem_fieldRange.mp (SIC.complex_descent F z alg fix)
  have rational : IsSquare (5 : ℚ) := by
    refine ⟨q,(algebraMap ℚ ℂ).injective ?_⟩
    rw [map_ofNat, map_mul, hq, ← pow_two, sq]
  obtain ⟨n,hn⟩ : IsSquare (5 : ℕ) := Rat.isSquare_ofNat_iff.mp rational
  by_cases h : n ≤ 2
  · have := Nat.mul_le_mul h h
    omega
  · have := Nat.mul_le_mul (show 3 ≤ n by omega) (show 3 ≤ n by omega)
    omega

end Sic4.Link
