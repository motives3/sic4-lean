import Sic4.AnchorDiagCombination
import Sic4.AnchorDiagIndex
import Sic4.AnchorDiagDigitsData

/-! Scale back the integer measurements and their approximate left inverse. -/
namespace Sic4.Anchor.DiagDigits
open Finset Round Data

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

noncomputable def measurement (i : Fin 637) (a : Fin 539) : ℝ := (A i a : ℝ) / 2^32
noncomputable def inverse (a : Fin 539) (i : Fin 637) : ℝ := (B a i : ℝ) / 2^32

theorem inverse_norm (hb : ∀ i, ∑ a, B a i ^ 2 ≤ 165^2 * 2^64) (i : Fin 637) :
    (∑ a, inverse a i ^ 2) ≤ 165^2 := by
  have u : (∑ a, (B a i : ℝ)^2) ≤ 165^2 * 2^64 := by exact_mod_cast hb i
  simp only [inverse,div_pow, ← sum_div]
  exact (div_le_iff₀ (by norm_num)).mpr (by norm_num at u ⊢; exact u)

theorem signed_sum (ha : 900^2 * (∑ a, (∑ i, A i a)^2) ≤ 2^64) :
    (∑ a, (∑ i, measurement i a)^2) ≤ (1/900)^2 := by
  have u : 900^2 * (∑ a, (∑ i, (A i a : ℝ))^2) ≤ 2^64 := by exact_mod_cast ha
  simp only [measurement,← sum_div,div_pow]
  linarith only [u]

theorem residual (h : ∀ a b, |(∑ i, B a i * A i b) -
    (if a=b then (2:ℤ)^64 else 0)| ≤ 2^50) :
    (∑ a, ∑ b, ((∑ i, inverse a i * measurement i b) -
      if a=b then (1:ℝ) else 0)^2) ≤ (1/8)^2 := by
  calc
    _ ≤ ∑ _a : Fin 539, ∑ _b : Fin 539, ((2:ℝ)^50/2^64)^2 := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      have u : |(∑ i, (B a i : ℝ) * (A i b : ℝ)) -
          (if a=b then (2:ℝ)^64 else 0)| ≤ 2^50 := by exact_mod_cast h a b
      simp only [inverse,measurement,div_mul_div_comm,← pow_add,← sum_div]
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      by_cases e : a=b
      · rw [if_pos e] at u ⊢
        rw [abs_le] at u ⊢
        constructor <;> linarith only [u.1,u.2]
      rw [if_neg e] at u ⊢
      rw [sub_zero, abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(32+32))]
      exact div_le_div_of_nonneg_right (by simpa using u) (by positivity)
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
      norm_num

end Sic4.Anchor.DiagDigits
