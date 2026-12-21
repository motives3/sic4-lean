import Sic4.DyadTree
import Sic4.PoleStability

/-! Rank bounds for covers of the active labels. -/

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {P : Finset (Set ι)}

private theorem rows_pos (h : Restrictions N) {H : Set ι} (hn : H.Nonempty) :
    1 ≤ finrank F (rows N H) := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := h.row i
  apply Submodule.one_le_finrank_iff.mpr
  intro e
  have mem : N.row i ∈ rows N H := Submodule.subset_span ⟨i,hi,rfl⟩
  rw [e, Submodule.mem_bot] at mem
  exact hj (congrFun mem j)

theorem dims_pos (h : Restrictions N) {H : Set ι} (hn : H.Nonempty) :
    1 ≤ finrank F (rows N H) ∧ 1 ≤ finrank F (cols N H) :=
  ⟨rows_pos h hn, rows_pos h.transposed hn⟩

private theorem rows_total (N : Matrix ι ι F) (P : Finset (Set ι)) :
    finrank F (rows N (⋃ G ∈ (P : Set (Set ι)), G)) ≤ ∑ G ∈ P, finrank F (rows N G) := by
  induction P using Finset.induction_on with
  | empty => simp [rows]
  | @insert H P hH ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, rows_union, Finset.sum_insert hH]
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (rows N H)
      (rows N (⋃ G ∈ (P : Set (Set ι)), G))
    omega

private theorem row_total_of_deletion (h : Restrictions N) (cover : ∀ i, ∃ H ∈ P, i ∈ H)
    (H : Set ι) (hH : H ∈ P) (one : finrank F (rows N H) = 1) :
    5 ≤ ∑ G ∈ P, finrank F (rows N G) := by
  have full : finrank F (rows N Hᶜ) = 4 := by
    rw [rows_rank]
    apply h.row_stable
    rw [← rows_rank, compl_compl, one]
  have sub : rows N Hᶜ ≤ rows N (⋃ G ∈ (P.erase H : Set (Set ι)), G) := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro i hi
    obtain ⟨G,hG,hg⟩ := cover i
    have ne : G ≠ H := by rintro rfl; exact hi hg
    exact Set.mem_iUnion₂.mpr ⟨G, Finset.mem_erase.mpr ⟨ne,hG⟩, hg⟩
  have bound := (Submodule.finrank_mono sub).trans (rows_total N (P.erase H))
  rw [← Finset.sum_erase_add _ _ hH, one]
  omega

/-- A part of rank one leaves a complement of rank four. The remaining
parts cover that complement, even if some parts overlap. -/
theorem deletion_totals (h : Restrictions N) (cover : ∀ i, ∃ H ∈ P, i ∈ H) :
    (∀ H ∈ P, finrank F (rows N H) = 1 → 5 ≤ ∑ G ∈ P, finrank F (rows N G)) ∧
    (∀ H ∈ P, finrank F (cols N H) = 1 → 5 ≤ ∑ G ∈ P, finrank F (cols N G)) :=
  ⟨row_total_of_deletion h cover, row_total_of_deletion h.transposed cover⟩

end Sic4.DyadSplit
