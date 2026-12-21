import Sic4.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Cubic variation of four columns with one fixed row. -/
noncomputable section
namespace Sic4.Six
open Matrix

private theorem prod_three (c : ℂ) (u v : Fin 3 → ℂ) :
    ∃ p q : ℂ, ∀ t : ℂ, c * (∏ i, (u i + t * v i)) =
      c * (∏ i, u i) + t*p + t^2*q + t^3 * (c * ∏ i, v i) := by
  refine ⟨c * (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2),
    c * (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2), ?_⟩
  intro t
  simp only [Fin.prod_univ_three]
  ring

private theorem fixed_product (b : ℂ) (u v : Fin 4 → ℂ) (k : Fin 4) :
    ∃ p q : ℂ, ∀ t : ℂ, b * (∏ i, if i = k then u i else u i + t * v i) =
      b * (∏ i, u i) + t*p + t^2*q + t^3 * (b * ∏ i, if i = k then u i else v i) := by
  obtain ⟨p,q,e⟩ := prod_three (b * u k) (fun i => u (k.succAbove i))
    (fun i => v (k.succAbove i))
  refine ⟨p,q,?_⟩
  intro t
  simp only [Fin.prod_univ_succAbove (n := 3) _ k, if_pos, Fin.succAbove_ne,
    if_false, ← mul_assoc]
  simpa only [← mul_assoc] using e t

/-- The left columns are fixed and vanish on row `s`. The top coefficient
of the variation in the right columns uses the same fixed row. -/
theorem det_cubic (M N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (s : Fin 4 ⊕ Fin 4) (zeros : ∀ i, M s (Sum.inl i) = 0) :
    ∃ p q : ℂ, ∀ t : ℂ,
      (Matrix.of fun i j => Sum.elim (fun k : Fin 4 => M i (Sum.inl k))
        (fun k : Fin 4 => if i = s then M s (Sum.inr k)
          else M i (Sum.inr k) + t * N i (Sum.inr k)) j).det =
        M.det + t*p + t^2*q + t^3*(Matrix.of fun i j =>
          Sum.elim (fun k : Fin 4 => M i (Sum.inl k))
            (fun k : Fin 4 => if i = s then M s (Sum.inr k) else N i (Sum.inr k)) j).det := by
  let L (σ : Equiv.Perm (Fin 4 ⊕ Fin 4)) :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, M (σ (Sum.inl i)) (Sum.inl i)
  have terms (σ : Equiv.Perm (Fin 4 ⊕ Fin 4)) : ∃ p q : ℂ, ∀ t : ℂ,
      L σ * (∏ i : Fin 4, if σ (Sum.inr i) = s then M s (Sum.inr i)
        else M (σ (Sum.inr i)) (Sum.inr i) + t * N (σ (Sum.inr i)) (Sum.inr i)) =
      L σ * (∏ i : Fin 4, M (σ (Sum.inr i)) (Sum.inr i)) + t*p + t^2*q +
        t^3 * (L σ * ∏ i : Fin 4, if σ (Sum.inr i) = s then M s (Sum.inr i)
          else N (σ (Sum.inr i)) (Sum.inr i)) := by
    obtain ⟨j,hj⟩ := σ.surjective s
    cases j with
    | inl k =>
      have z : L σ = 0 := by
        have h : (∏ i : Fin 4, M (σ (Sum.inl i)) (Sum.inl i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hj, zeros])
        dsimp only [L]
        rw [h, mul_zero]
      exact ⟨0,0,fun _ => by simp [z]⟩
    | inr k =>
      have eq (i : Fin 4) : σ (Sum.inr i) = s ↔ i = k := by
        rw [← hj, σ.injective.eq_iff, Sum.inr.injEq]
      have repl (i : Fin 4) (hi : i = k) : M s (Sum.inr i) =
          M (σ (Sum.inr i)) (Sum.inr i) := by rw [(eq i).mpr hi]
      simp only [eq]
      simpa +contextual only [repl] using fixed_product (L σ) (fun i => M (σ (Sum.inr i)) (Sum.inr i))
        (fun i => N (σ (Sum.inr i)) (Sum.inr i)) k
  choose p q hp using terms
  refine ⟨∑ σ, p σ, ∑ σ, q σ, ?_⟩
  intro t
  simp only [Matrix.det_apply', Fintype.prod_sum_type, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [L, mul_assoc] using hp σ t

end Sic4.Six
