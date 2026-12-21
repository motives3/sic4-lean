import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank loss when two matrices with prescribed row and column spaces are added. -/

namespace Sic4.DyadSplit
open Matrix Module

variable {ι F : Type} [Field F] [Fintype ι]

/-- The intersections of the row and column spaces bound the rank lost on addition. -/
theorem rank_merge (A B : Matrix ι ι F) (R S C D : Submodule F (ι → F))
    (ar : ∀ i, A.row i ∈ R) (br : ∀ i, B.row i ∈ S)
    (ac : ∀ i, A.col i ∈ C) (bc : ∀ i, B.col i ∈ D) :
    A.rank + B.rank ≤ (A+B).rank + finrank F ↥(R ⊓ S) + finrank F ↥(C ⊓ D) := by
  let T := fromRows A B
  -- Stacking the rows loses at most the dimension of their common span.
  have stacked : A.rank + B.rank ≤ T.rank + finrank F ↥(R ⊓ S) := by
    let U := Submodule.span F (Set.range A.row)
    let V := Submodule.span F (Set.range B.row)
    have hu : U ≤ R := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ar i)
    have hv : V ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact br i)
    have rows : Set.range T.row = Set.range A.row ∪ Set.range B.row :=
      Set.Sum.elim_range A.row B.row
    rw [A.rank_eq_finrank_span_row, B.rank_eq_finrank_span_row, T.rank_eq_finrank_span_row,
      rows, Submodule.span_union, ← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add_left (Submodule.finrank_mono (inf_le_inf hu hv)) _
  have ca : LinearMap.range A.mulVecLin ≤ C := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ac i)
  have db : LinearMap.range B.mulVecLin ≤ D := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact bc i)
  -- On the kernel of A+B, the common value Ax = -Bx lies in both column spaces.
  let K := LinearMap.ker (A+B).mulVecLin
  let f := A.mulVecLin.comp K.subtype
  have cancel (x : K) : A.mulVecLin x.val + B.mulVecLin x.val = 0 := by
    have h := LinearMap.mem_ker.mp x.property
    rwa [Matrix.mulVecLin_add, LinearMap.add_apply] at h
  have image : LinearMap.range f ≤ C ⊓ D := by
    rintro _ ⟨x,rfl⟩
    refine ⟨ca ⟨x.val,rfl⟩, ?_⟩
    change A.mulVecLin x.val ∈ D
    rw [eq_neg_of_add_eq_zero_left (cancel x)]
    exact D.neg_mem (db ⟨x.val,rfl⟩)
  have null : (LinearMap.ker f).map K.subtype ≤ LinearMap.ker T.mulVecLin := by
    rintro _ ⟨x,hx,rfl⟩
    have ha : A.mulVecLin x.val = 0 := hx
    have hb := cancel x
    rw [ha, zero_add] at hb
    apply LinearMap.mem_ker.mpr
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i => exact congrFun hb i
  have h₁ := Submodule.finrank_mono image
  have h₂ := Submodule.finrank_mono null
  rw [Submodule.finrank_map_subtype_eq] at h₂
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ : (A+B).rank + finrank F K = finrank F (ι → F) :=
    (A+B).mulVecLin.finrank_range_add_finrank_ker
  have h₅ : T.rank + finrank F (LinearMap.ker T.mulVecLin) = finrank F (ι → F) :=
    T.mulVecLin.finrank_range_add_finrank_ker
  omega

end Sic4.DyadSplit
