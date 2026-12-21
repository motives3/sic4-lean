import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two nontrivial autocorrelations of a five-coordinate orbit profile. -/

noncomputable section
namespace Sic4

def fifthDFT (z : ℂ) (x : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ Finset.range 5, z^(j*t)*x j

private theorem fifth_coefficients (z : ℂ) (hz : z^5 = 1) (hne : z ≠ 1) :
    (1 + z + z^2 + z^3 + z^4 = 0) ∧ (z + z^4 - (z^2 + z^3) ≠ 0) := by
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hz
  · have nz : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
    have ns : z^2 ≠ 1 := by
      intro h
      apply hne
      rw [show z^5 = (z^2)^2 * z by ring, h, one_pow, one_mul] at hz
      exact hz
    rw [show z + z^4 - (z^2 + z^3) = z*(z-1)*(z^2-1) by ring]
    exact mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr hne)) (sub_ne_zero.mpr ns)

/-- Product of opposing Fourier coordinates at frequencies 1 and 4. -/
private theorem fifth_pair₁ (z A B C : ℂ) (hz : z^5 = 1)
    (h : (-z + z^2*A + z^3*B + z^4*C) * (-z^4 + z^3*A + z^2*B + z*C) = 5) :
    (1 + A^2 + B^2 + C^2) + (z + z^4)*(-A+A*B+B*C) +
      (z^2 + z^3)*(-B-C+C*A) = 5 := by
  linear_combination h -
    (1 + A^2 + B^2 + C^2 + z*(-A+A*B+B*C) + z^2*(C*A-B) - z^3*C) * hz

/-- Product at frequencies 2 and 3. -/
private theorem fifth_pair₂ (z A B C : ℂ) (hz : z^5 = 1)
    (h : (-z^2 + z^4*A + z*B + z^3*C) * (-z^3 + z*A + z^4*B + z^2*C) = 5) :
    (1 + A^2 + B^2 + C^2) + (z^2 + z^3)*(-A+A*B+B*C) +
      (z + z^4)*(-B-C+C*A) = 5 := by
  linear_combination h -
    (1 + A^2 + B^2 + C^2 + z*(-B-C+C*A) + z^2*(B*C-A) + z^3*A*B) * hz

/-- Each cyclic correlation is −1. No ordering or positivity is used. -/
private theorem fifth_correlations (z A B C : ℂ) (hz : z^5 = 1) (hne : z ≠ 1)
    (hs : -1 + A + B + C = 0)
    (ha : (1 + A^2 + B^2 + C^2) + (z + z^4)*(-A+A*B+B*C) +
      (z^2 + z^3)*(-B-C+C*A) = 5)
    (hb : (1 + A^2 + B^2 + C^2) + (z^2 + z^3)*(-A+A*B+B*C) +
      (z + z^4)*(-B-C+C*A) = 5) :
    (-A+A*B+B*C = -1) ∧ (-B-C+C*A = -1) := by
  obtain ⟨cyc, diff⟩ := fifth_coefficients z hz hne
  have eq : -A+A*B+B*C = -B-C+C*A := by
    apply mul_left_cancel₀ diff
    linear_combination ha - hb
  rw [eq] at ha
  have out : -B-C+C*A = -1 := by
    linear_combination ((-1 + A + B + C) * hs - ha - 2*eq + (-B-C+C*A)*cyc) / 5
  exact ⟨eq.trans out, out⟩

private theorem fifth_factor (A B C : ℂ)
    (hs : -1 + A + B + C = 0) (hl : -A+A*B+B*C = -1) (hm : -B-C+C*A = -1) :
    A * (B - 1) = 0 := by
  have factor : A * (1 + C) = 0 := by linear_combination hs + hm
  rcases mul_eq_zero.mp factor with h | h
  · rw [h, zero_mul]
  · have sq : (B-1)^2 = 0 := by
      linear_combination (B-1)*hs + h - hl
    rw [sq_eq_zero_iff.mp sq, mul_zero]

theorem fifth_profile (z : ℂ) (hz : z^5=1) (hne : z ≠ 1)
    (x : ℕ → ℂ) (h0 : x 0=0) (h1 : x 1 = -1) (hs : (∑ j ∈ Finset.range 5, x j) = 0)
    (h14 : fifthDFT z x 1 * fifthDFT z x 4 = 5)
    (h23 : fifthDFT z x 2 * fifthDFT z x 3 = 5) : x 2 * (x 3 - 1) = 0 := by
  have hpow (j : ℕ) : z^(5+j) = z^j := by rw [pow_add, hz, one_mul]
  norm_num [Finset.sum_range_succ, fifthDFT, h0, h1] at hs h14 h23
  have p6 := hpow 1
  have p8 := hpow 3
  have p9 := hpow 4
  have p12 : z^12 = z^2 := (hpow 7).trans (hpow 2)
  have p16 : z^16 = z := (hpow 11).trans ((hpow 6).trans ((hpow 1).trans (pow_one z)))
  norm_num at p6 p8 p9
  rw [p8, p12, p16] at h14
  rw [p6, p8, p9, p12] at h23
  obtain ⟨hl, hm⟩ := fifth_correlations z (x 2) (x 3) (x 4) hz hne hs
    (fifth_pair₁ _ _ _ _ hz h14) (fifth_pair₂ _ _ _ _ hz h23)
  exact fifth_factor _ _ _ hs hl hm

end Sic4
