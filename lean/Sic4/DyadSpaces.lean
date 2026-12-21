import Mathlib.LinearAlgebra.Matrix.Rank

/-! Row and column spaces of families of dyads. -/

namespace Sic4.DyadSplit

open Matrix Module

variable {ι F : Type} [Field F] (N : Matrix ι ι F)

def atom (i : ι) := vecMulVec (N.col i) (N.row i)

def space (H : Set ι) := Submodule.span F (atom N '' H)

def rows (H : Set ι) := Submodule.span F (N.row '' H)

def cols (H : Set ι) := Submodule.span F (N.col '' H)

variable {N}

private theorem atom_col (i j : ι) : (atom N i).col j = N i j • N.col i := by
  funext k
  exact mul_comm (N k i) (N i j)

private theorem row_col_mem {H : Set ι} {M : Matrix ι ι F} (h : M ∈ space N H) (i : ι) :
    M.row i ∈ rows N H ∧ M.col i ∈ cols N H := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [atom_col]
    exact ⟨(rows N H).smul_mem (N i j) (Submodule.subset_span ⟨j, hj, rfl⟩),
      (cols N H).smul_mem (N j i) (Submodule.subset_span ⟨j, hj, rfl⟩)⟩
  | zero => exact ⟨(rows N H).zero_mem, (cols N H).zero_mem⟩
  | add _ _ _ _ hx hy =>
    exact ⟨(rows N H).add_mem hx.1 hy.1, (cols N H).add_mem hx.2 hy.2⟩
  | smul a _ _ hx =>
    exact ⟨(rows N H).smul_mem a hx.1, (cols N H).smul_mem a hx.2⟩

theorem row_mem {H : Set ι} {M : Matrix ι ι F} (h : M ∈ space N H) (i : ι) :
    M.row i ∈ rows N H :=
  (row_col_mem h i).1

theorem col_mem {H : Set ι} {M : Matrix ι ι F} (h : M ∈ space N H) (i : ι) :
    M.col i ∈ cols N H :=
  (row_col_mem h i).2

/-- A nonzero entry in each factor lets us recover the other factor
from a single row or column of its dyad. -/
theorem factors_of_mem (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0)
    {H : Set ι} {i : ι} (h : atom N i ∈ space N H) :
    N.row i ∈ rows N H ∧ N.col i ∈ cols N H := by
  obtain ⟨j, hj⟩ := c i
  obtain ⟨k, hk⟩ := r i
  have hc := col_mem h k
  rw [atom_col] at hc
  exact ⟨((rows N H).smul_mem_iff hj).mp (row_mem h j),
    ((cols N H).smul_mem_iff hk).mp hc⟩

variable [Fintype ι]

theorem atom_rank (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0) (i : ι) :
    (atom N i).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le _ _) ?_
  by_contra! h
  obtain ⟨j, hj⟩ := c i
  obtain ⟨k, hk⟩ := r i
  have z : (atom N i).rank = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  rw [rank_eq_finrank_span_row, Submodule.finrank_eq_zero] at z
  have hz : (atom N i).row j ∈ Submodule.span F (Set.range (atom N i).row) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [z, Submodule.mem_bot] at hz
  exact mul_ne_zero hj hk (congrFun hz k)

theorem rows_rank (N : Matrix ι ι F) (H : Set ι) [Fintype H] :
    finrank F (rows N H) = (N.submatrix (Subtype.val : H → ι) id).rank := by
  rw [rows, rank_eq_finrank_span_row, Set.image_eq_range]
  rfl

omit [Fintype ι] in
theorem cols_rank (N : Matrix ι ι F) (H : Set ι) [Fintype H] :
    finrank F (cols N H) = (N.submatrix id (Subtype.val : H → ι)).rank := by
  rw [cols, rank_eq_finrank_span_cols, Set.image_eq_range]
  rfl

end Sic4.DyadSplit
