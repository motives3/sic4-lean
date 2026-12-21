import Sic4.PoleThreeBlocks

/-! Restricting the two moment identities along a direct sum of row spaces. -/

namespace Sic4.PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- In rank four, row ranks bounded by three and one force every row
dependence to split. This applies to both the linear and polarized tests. -/
theorem row_split_moments (m : Moments N Set.univ) (rk : N.rank = 4)
    (shared : (N.submatrix (Subtype.val : ↥(Hᶜ : Set ι) → ι) id).rank ≤ 1)
    (outer : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3) :
    Moments N H ∧ Moments N Hᶜ := by
  let U (D : Set ι) := Submodule.span F (N.row '' D)
  have dim (D : Set ι) : Module.finrank F (U D) =
      (N.submatrix (Subtype.val : D → ι) id).rank := by
    dsimp only [U]
    rw [Matrix.rank_eq_finrank_span_row, Set.image_eq_range]
    rfl
  have full : Module.finrank F ↥(U H ⊔ U Hᶜ) = 4 := by
    rw [← rk, Matrix.rank_eq_finrank_span_row]
    dsimp only [U]
    rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]
  have sep : Disjoint (U H) (U Hᶜ) := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U H) (U Hᶜ)
    rw [full, dim H, dim Hᶜ] at h
    omega
  have restrict (A : Set ι) (ha : Disjoint (U A) (U Aᶜ)) : Moments N A := by
    have local_sum (w : ι → F) (zero : ∀ k, ∑ j, w j * N j k = 0) (k : ι) :
        ∑ j ∈ A.toFinset, w j * N j k = 0 := by
      let X (D : Set ι) := ∑ j ∈ D.toFinset, w j • N.row j
      have mem (D : Set ι) : X D ∈ U D := by
        apply Submodule.sum_mem
        intro j hj
        exact (U D).smul_mem _ (Submodule.subset_span ⟨j, Set.mem_toFinset.mp hj, rfl⟩)
      have total : X A + X Aᶜ = 0 := by
        dsimp only [X]
        rw [Set.toFinset_compl, Finset.sum_add_sum_compl]
        funext t
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.row] using zero t
      have z : X A = 0 := by
        apply Submodule.disjoint_def.mp ha _ (mem A)
        rw [eq_neg_of_add_eq_zero_left total]
        exact (U Aᶜ).neg_mem (mem Aᶜ)
      simpa only [X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row] using congrFun z k
    constructor
    · intro i k
      exact local_sum (fun j => N i j)
        (fun t => by simpa only [Set.toFinset_univ] using m.1 i t) k
    · intro i k r t
      have zero (u : ι) : ∑ j, N i j * N j k * N r j * N j u = 0 := by
        simpa only [Set.toFinset_univ, mul_assoc] using m.2 i k r u
      simpa only [mul_assoc] using local_sum (fun j => N i j * N j k * N r j) zero t
  exact ⟨restrict H sep, restrict Hᶜ (by rw [compl_compl]; exact sep.symm)⟩

end Sic4.PolePartition
