import Sic4.AnchorDiagTrunc
import Sic4.AnchorDiagDigits
import Sic4.AnchorDiagIndex
import Sic4.AnchorRowNorm

/-! # A priori digit bound for the diagonal residual

Before reading any signed digit we bound its magnitude using only
the input field widths, the row count and the two possible radicals.
-/
namespace Sic4.Anchor.Data

open Finset
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private theorem measure_term_bound (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539)
    (r s : Fin (size b)) : |diagTerm b i a r s| ≤ 2^361 := by
  have hm : |(rationalRows b r s).dot parameter a| ≤ 2^154 :=
    (single_le_sum (f := fun t => |(rationalRows b r s).dot parameter t|)
      (fun _ _ => abs_nonneg _) (mem_univ a)).trans (dot_mass _)
  have he : |(2:ℤ)^(Pivots.shift b r + Pivots.shift b s)| ≤ 2^32 := by
    rw [abs_of_pos (by positivity)]
    exact pow_le_pow_right₀ (by decide) (Nat.add_le_add (shift_le b r) (shift_le b s))
  have hq : |q80 (rationalRows b r s).rad| ≤ 2^82 := by
    unfold q80
    rw [abs_of_nonneg (by positivity)]
    suffices Nat.sqrt ((rationalRows b r s).rad * 2^160) ≤ 2^82 by exact_mod_cast this
    refine (Nat.sqrt_le_sqrt ?_).trans_eq (Nat.sqrt_eq' (2^82))
    rcases rad_cases b r s with h | h <;> rw [h] <;> decide +kernel
  have hd : |((4320 / (rationalRows b r s).den : ℕ) : ℤ)| ≤ 4320 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.div_le_self 4320 (rationalRows b r s).den
  simp only [diagTerm, abs_mul]
  have h₀ := mul_le_mul ((Pivots.payload b).Y_bound r i)
    ((Pivots.payload b).Y_bound s i) (abs_nonneg _) (by positivity)
  have h₁ := mul_le_mul h₀ he (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul h₁ hq (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul h₂ hd (abs_nonneg _) (by positivity)
  exact (mul_le_mul h₃ hm (abs_nonneg _) (by positivity)).trans (by decide +kernel)

theorem measure_size (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539) :
    |diagNumerator b i a - DiagDigits.A (Diag.number ⟨b,i⟩) a * (4320*2^224)| ≤ 2^405 := by
  have hd : |diagNumerator b i a| ≤ 242 * 242 * 2^361 := by
    unfold diagNumerator
    calc
      _ ≤ ∑ _r : Fin (size b), ∑ _s : Fin (size b), (2:ℤ)^361 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => measure_term_bound b i a r s)
      _ ≤ _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← mul_assoc]
        have h : (size b : ℤ) ≤ 242 := by exact_mod_cast sizes b
        exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) h) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by positivity : 0 < (4320:ℤ)*2^224)]
  exact (add_le_add hd (mul_le_mul_of_nonneg_right
    (DiagDigits.A_bound32 _ _) (by positivity))).trans (by decide +kernel)

end Sic4.Anchor.Data
