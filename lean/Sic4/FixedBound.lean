import Sic4.Rigidity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Abel

/-! A prime-order symmetry cannot fix three SIC labels. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC)

private theorem independent_star_three (a : Fin 3 → Label) (ha : Function.Injective a) :
    LinearIndependent ℂ (fun i => star (S.v (a i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hc' : ∑ j, (star (c j)) • (S.v ∘ a) j = 0 := by
    funext k
    have e := congrArg (fun y : Vec => star (y k)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
      Pi.zero_apply, star_sum, StarMul.star_mul, star_star, star_zero] at e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Pi.zero_apply, mul_comm] using e
  have e := (Fintype.linearIndependent_iff.mp (S.independent_three a ha)) _ hc' i
  simpa using congrArg star e

private theorem independent_differences (a : Fin 3 → Label) (ha : Function.Injective a)
    (u v : ℂ) : LinearIndependent ℂ
    ![S.v (a 1) - u • S.v (a 0), S.v (a 2) - v • S.v (a 0)] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let d : Fin 3 → ℂ := ![-(c 0 * u) - c 1 * v, c 0, c 1]
  have e : ∑ j, d j • (S.v ∘ a) j = 0 := by
    simp [Fin.sum_univ_succ, smul_sub, smul_smul] at hc
    simp [d, Fin.sum_univ_succ, sub_smul, neg_smul]
    refine Eq.trans ?_ hc
    abel
  have all := Fintype.linearIndependent_iff.mp (S.independent_three a ha) d e
  have cases : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  rcases cases with rfl | rfl
  · exact all 1
  · exact all 2

/-- Two triples cannot have their cross Gram supported on one common ratio. -/
theorem no_three_orthogonal_differences (a b : Fin 3 → Label)
    (ha : Function.Injective a) (hb : Function.Injective b) (u v : ℂ)
    (h1 : ∀ i, overlap (S.v (b i)) (S.v (a 1) - u • S.v (a 0)) = 0)
    (h2 : ∀ i, overlap (S.v (b i)) (S.v (a 2) - v • S.v (a 0)) = 0) : False := by
  let A : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of (fun i => star (S.v (b i)))
  let B : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of ![S.v (a 1) - u • S.v (a 0), S.v (a 2) - v • S.v (a 0)]
  have rkA : A.rank = Fintype.card (Fin 3) :=
    LinearIndependent.rank_matrix (M := A) (S.independent_star_three b hb)
  have rkB : B.rank = Fintype.card (Fin 2) :=
    LinearIndependent.rank_matrix (M := B) (S.independent_differences a ha u v)
  have prod : A * Bᵀ = 0 := by
    apply Matrix.ext
    intro i j
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl
    · exact h1 i
    · exact h2 i
  have r := Matrix.rank_add_rank_le_card_of_mul_eq_zero prod
  rw [rkA, Matrix.rank_transpose, rkB] at r
  norm_num at r

private theorem moved_three (σ : Equiv.Perm Label) (hp : Nat.Prime (orderOf σ))
    (hne : orderOf σ ≠ 2) :
    ∃ j : Label, Function.Injective (fun i : Fin 3 => (σ ^ (i : ℕ)) j) := by
  have hσ : σ ≠ 1 := fun h => hp.ne_one (orderOf_eq_one_iff.mpr h)
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra no
    apply hσ
    apply Equiv.ext
    intro j
    change σ j = j
    exact by_contra fun h => no ⟨j, h⟩
  have hc : Nat.Coprime 2 (orderOf σ) :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)
  have h2 : (σ^2) j ≠ j := by
    rw [← Equiv.Perm.mem_support, Equiv.Perm.support_pow_coprime hc]
    exact Equiv.Perm.mem_support.mpr hj
  have h21 : (σ^2) j ≠ σ j := by
    rw [sq, Equiv.Perm.mul_apply]
    exact σ.injective.ne hj
  refine ⟨j, ?_⟩
  intro a b hab
  have cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases a with rfl | rfl | rfl <;> rcases cases b with rfl | rfl | rfl <;>
    first | rfl | exact False.elim (hj hab) | exact False.elim (hj hab.symm)
              | exact False.elim (h2 hab) | exact False.elim (h2 hab.symm)
              | exact False.elim (h21 hab) | exact False.elim (h21 hab.symm)

theorem prime_fixed_bound (σ : Equiv.Perm Label) (hp : Nat.Prime (orderOf σ))
    (free2 : orderOf σ = 2 → ∀ i, σ i ≠ i)
    (orth : ∀ a b j : Label, σ a = a → σ b = b → ∀ n : ℕ,
      overlap (S.v ((σ ^ n) j)) (S.v b - (overlap (S.v j) (S.v b) /
        overlap (S.v j) (S.v a)) • S.v a) = 0) :
    (fixed σ).card ≤ 2 := by
  by_contra! h
  have card : Fintype.card (Fin 3) ≤ Fintype.card (fixed σ) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let a : Fin 3 → Label := fun i => (e i).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have f (i : Fin 3) : σ (a i) = a i := (Finset.mem_filter.mp (e i).property).2
  obtain ⟨j, hj⟩ := moved_three σ hp (fun h2 => free2 h2 _ (f 0))
  exact S.no_three_orthogonal_differences a _ ha hj _ _
    (fun i => orth _ _ j (f 0) (f 1) i) (fun i => orth _ _ j (f 0) (f 2) i)

end Sic4.SIC
