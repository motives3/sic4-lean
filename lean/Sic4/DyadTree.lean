import Sic4.DyadSpaces
import Sic4.DyadSylvester

/-! The two-factor splitting inequality, in matrix form. A decomposition
is a binary tree of disjoint spans whose leaves satisfy the factor bound. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module
open scoped Classical
variable {ι F : Type} [Field F] {N : Matrix ι ι F} {H G : Set ι}

theorem space_union (N : Matrix ι ι F) (H G : Set ι) :
    space N (H ∪ G) = space N H ⊔ space N G := by
  rw [space, Set.image_union, Submodule.span_union]
  rfl

theorem rows_union (N : Matrix ι ι F) (H G : Set ι) :
    rows N (H ∪ G) = rows N H ⊔ rows N G := by
  rw [rows, Set.image_union, Submodule.span_union]
  rfl

theorem cols_union (N : Matrix ι ι F) (H G : Set ι) :
    cols N (H ∪ G) = cols N H ⊔ cols N G := by
  rw [cols, Set.image_union, Submodule.span_union]
  rfl

theorem space_mono (N : Matrix ι ι F) (h : H ⊆ G) : space N H ≤ space N G :=
  Submodule.span_mono (Set.image_mono h)

theorem atom_mem (N : Matrix ι ι F) {i : ι} (h : i ∈ H) : atom N i ∈ space N H :=
  Submodule.subset_span ⟨i,h,rfl⟩

theorem atom_ne (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0) (i : ι) :
    atom N i ≠ 0 := by
  obtain ⟨j,hj⟩ := c i
  obtain ⟨k,hk⟩ := r i
  exact fun h => mul_ne_zero hj hk (congrArg (fun M => M j k) h)

theorem separate (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0)
    (d : Disjoint (space N H) (space N G)) : Disjoint H G :=
  Set.disjoint_left.mpr fun i hi hj =>
    atom_ne r c i (Submodule.disjoint_def.mp d _ (atom_mem N hi) (atom_mem N hj))

variable [Fintype ι]

def Bound (N : Matrix ι ι F) (H : Set ι) (k : ℕ) : Prop :=
  finrank F (rows N H) + finrank F (cols N H) ≤ finrank F (space N H) + k

inductive Tree (N : Matrix ι ι F) : Set ι → Prop
  | leaf {H : Set ι} (bound : Bound N H 1) : Tree N H
  | join {H G : Set ι} (left : Tree N H) (right : Tree N G)
      (dis : Disjoint (space N H) (space N G)) : Tree N (H ∪ G)

theorem dim_union (d : Disjoint (space N H) (space N G)) :
    finrank F (space N (H ∪ G)) = finrank F (space N H) + finrank F (space N G) := by
  rw [space_union, ← Submodule.finrank_sup_add_finrank_inf_eq,
    disjoint_iff.mp d, finrank_bot, add_zero]

theorem merge {M L : Matrix ι ι F} (d : Disjoint (space N H) (space N G))
    (hm : M ∈ space N H) (hl : L ∈ space N G)
    (a : Bound N H M.rank) (b : Bound N G L.rank) :
    Bound N (H ∪ G) (M+L).rank := by
  have loss := rank_merge M L (rows N H) (rows N G) (cols N H) (cols N G)
    (row_mem hm) (row_mem hl) (col_mem hm) (col_mem hl)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (rows N H) (rows N G)
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (cols N H) (cols N G)
  unfold Bound at *
  rw [rows_union,cols_union,dim_union d]
  omega

end Sic4.DyadSplit
