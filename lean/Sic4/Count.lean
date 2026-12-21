import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The arithmetic step in the fixed-line argument for involutions. -/

namespace Sic4

/-- In the involution trace identity, `f` counts fixed lines and `k` is the
signed count of the moving lines. Either choice of square root works. -/
theorem count_dichotomy (f : ℕ) (k : ℤ) (z : ℂ) (hz : z^2 = 5)
    (h : ((f : ℂ) + k / z)^2 = 16 * f) : f = 0 ∨ f = 16 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  have hf' : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf
  by_cases hk : k = 0
  · rw [hk, Int.cast_zero, zero_div, add_zero] at h
    have he : (f : ℂ) * ((f : ℂ) - 16) = 0 := by linear_combination h
    have hf16 : (f : ℂ) = 16 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hf')
    exact_mod_cast hf16
  -- A nonzero cross term would express z as a rational number.
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hz' : z ≠ 0 := by
    intro he
    rw [he] at hz
    norm_num at hz
  have hm : (z * (f : ℂ) + k)^2 = 5 * (16 * f) := by
    calc
      _ = (z * ((f : ℂ) + k / z))^2 := by rw [mul_add, mul_div_cancel₀ _ hz']
      _ = _ := by rw [mul_pow, hz, h]
  let q : ℚ := (80 * (f : ℚ) - 5 * (f : ℚ)^2 - (k : ℚ)^2) / (2 * (f : ℚ) * k)
  have hq : (q : ℂ) = z := by
    dsimp [q]
    push_cast
    have hd : 2 * (f : ℂ) * k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hf') hk'
    apply (div_eq_iff hd).mpr
    linear_combination (f : ℂ)^2 * hz - hm
  exfalso
  have h5 : q * q = 5 := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul, hq, ← sq, hz]
    norm_num
  have hh := (Rat.exists_mul_self (5 : ℚ)).mp ⟨q, h5⟩
  rw [Rat.sqrt_ofNat, show Nat.sqrt 5 = 2 from (Nat.eq_sqrt.mpr (by decide)).symm] at hh
  norm_num at hh

end Sic4
