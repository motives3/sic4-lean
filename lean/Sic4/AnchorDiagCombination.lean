import Sic4.AnchorDiagInputs
import Sic4.AnchorDiagCriterion
import Sic4.AnchorDiagError

/-!
# From a diagonal certificate to the exact separation test

The 637 rows have a common rounding tolerance. The effect of correcting
the kernels is summed over the twelve blocks with their individual norm
bounds.
-/

namespace Sic4.Anchor.Data
open Finset Round

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem specific_total : (∑ b, (specificBound b : ℝ)) = 722 := by
  have t : (∑ b, specificBound b) = 722 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide +kernel
  exact_mod_cast t

private theorem rounding (u v x : Fin 539 → ℝ)
    (h : ∀ a, |u a - v a| ≤ 1 / 2^31) :
    |∑ a, (u a - v a) * x a| ≤ (24 / 2^31) * Real.sqrt (sqNorm x) := by
  have hsq : (∑ a, (u a - v a)^2) ≤ (24 / 2^31)^2 := by
    calc
      _ ≤ ∑ _ : Fin 539, ((1 : ℝ) / 2^31)^2 := by
        refine sum_le_sum fun a _ => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h a) 2
      _ ≤ _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num
  have hx : 0 ≤ sqNorm x := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hx]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun a => u a - v a) x).trans
    (mul_le_mul_of_nonneg_right hsq hx)

private theorem negative_part (u v w x : Fin 539 → ℝ)
    (h : ∀ a, |u a - v a| ≤ 1 / 2^31) (hp : 0 ≤ ∑ a, w a * x a) :
    max 0 (-(∑ a, u a * x a)) ≤ (24 / 2^31) * Real.sqrt (sqNorm x) +
      |∑ a, (w a - v a)*x a| := by
  refine max_le (by positivity) ?_
  have h1 := (neg_le_abs _).trans (rounding u v x h)
  have h2 := le_abs_self (∑ a, (w a - v a)*x a)
  simp only [sub_mul,sum_sub_distrib] at h1 h2 ⊢
  linarith only [h1,h2,hp]

private theorem kernel_total (K : DiagK) (x : Fin 539 → ℝ)
    (close : ∀ b, rect (K b - mat40 (Pivots.Y b)) ≤ 1 / 2^50) :
    (∑ b, ∑ i, |∑ a, (compress (K b) (exactRows b) i i a -
      compress (mat40 (Pivots.Y b)) (exactRows b) i i a)*x a|) ≤
      81*(1/2^25)*722*Real.sqrt (sqNorm x) := by
  rw [← specific_total,mul_sum,sum_mul]
  refine sum_le_sum fun b _ => ?_
  exact Diag.diagonal_error (K b) (mat40 (Pivots.Y b)) (exactRows b) x (specificBound b)
    (kernel_bound _ (Pivots.kernel_size b)) ((close b).trans_eq (by norm_num))
    (exact_tensor_bound b) (Nat.cast_nonneg _)

/-- It suffices to check a left inverse, a signed column sum and a
uniform error bound for each entry of the approximate diagonal array. -/
theorem diag_condition (f : (Σ b : Fin 12, Fin (Pivots.extra b)) ≃ Fin 637)
    (A : Fin 637 → Fin 539 → ℝ) (B : Fin 539 → Fin 637 → ℝ)
    (hB : ∀ i, (∑ a, B a i ^ 2) ≤ 165^2)
    (hT : (∑ a, (∑ i, A i a)^2) ≤ (1/900)^2)
    (hE : (∑ a, ∑ b, ((∑ i, B a i * A i b) - if a = b then (1:ℝ) else 0)^2) ≤
      (1/8)^2)
    (hA : ∀ b i a, |A (f ⟨b,i⟩) a -
        compress (mat40 (Pivots.Y b)) (exactRows b) i i a| ≤ 1 / 2^31) :
    DiagCondition := by
  intro K close x ht
  apply Diag.direction_eq_zero A B x hB hT hE
  let penalty (p : Σ b : Fin 12, Fin (Pivots.extra b)) :=
    |∑ a, (compress (K p.1) (exactRows p.1) p.2 p.2 a -
        compress (mat40 (Pivots.Y p.1)) (exactRows p.1) p.2 p.2 a)*x a|
  let r := (24 / 2^31) * Real.sqrt (sqNorm x)
  have mass : (∑ p, penalty p) ≤ 81*(1/2^25)*722*Real.sqrt (sqNorm x) := by
    rw [Fintype.sum_sigma]
    exact kernel_total K x close
  calc
    _ = ∑ p, max 0 (-(∑ a, A (f p) a * x a)) :=
      (Fintype.sum_equiv f _ _ (fun _ => rfl)).symm
    _ ≤ ∑ p, (r + penalty p) := by
      refine sum_le_sum fun p _ => ?_
      exact negative_part _ _ _ _ (hA p.1 p.2) (ht p.1 p.2)
    _ = 637 * r + ∑ p, penalty p := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_congr f,Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    _ ≤ 637 * r + 81*(1/2^25)*722*Real.sqrt (sqNorm x) := add_le_add le_rfl mass
    _ ≤ _ := by
      unfold r
      linarith only [Real.sqrt_nonneg (sqNorm x)]

end Sic4.Anchor.Data
