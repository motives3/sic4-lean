import Sic4.DyadTree

/-! Gathering the summands used by one matrix. The cost of the gathered
part is bounded by the rank of the matrix, including the zero case. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module
open scoped Classical

private theorem regroup {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    {A B C D : Submodule F E} (ab : Disjoint A B) (cd : Disjoint C D)
    (all : Disjoint (A ⊔ B) (C ⊔ D)) :
    Disjoint (A ⊔ C) (B ⊔ D) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b,hb,d,hd,eq⟩ := Submodule.mem_sup.mp hy
  have hh : a - b = d - c := by rw [sub_eq_sub_iff_add_eq_add, add_comm d b]; exact eq.symm
  have z : a - b = 0 := by
    refine Submodule.disjoint_def.mp all _ ((A ⊔ B : Submodule F E).sub_mem
      (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)) ?_
    rw [hh]
    exact (C ⊔ D : Submodule F E).sub_mem (Submodule.mem_sup_right hd) (Submodule.mem_sup_left hc)
  have ea := sub_eq_zero.mp z
  have ec := sub_eq_zero.mp (hh.symm.trans z)
  rw [Submodule.disjoint_def.mp ab a ha (ea.symm ▸ hb),
    Submodule.disjoint_def.mp cd c hc (ec ▸ hd), add_zero]

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H G : Set ι}

omit [Fintype ι] in
theorem empty_bound (N : Matrix ι ι F) (k : ℕ) : Bound N ∅ k := by
  unfold Bound rows cols
  have h (f : ι → (ι → F)) : Submodule.span F (f '' (∅ : Set ι)) = ⊥ := by
    rw [Set.image_empty, Submodule.span_empty]
  rw [h,h,finrank_bot,zero_add]
  exact Nat.zero_le _

private theorem positive {M : Matrix ι ι F} (h : M ≠ 0) : 1 ≤ M.rank := by
  by_contra! e
  have z : M.rank = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)
  rw [rank_eq_finrank_span_row, Submodule.finrank_eq_zero] at z
  apply h
  ext i j
  have hi : M.row i ∈ Submodule.span F (Set.range M.row) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [z,Submodule.mem_bot] at hi
  exact congrFun hi j

/-- At each join the two projections are gathered separately. Their
subspaces can be put back together in the opposite order. -/
theorem Tree.gather (t : Tree N H) {M : Matrix ι ι F} (hm : M ∈ space N H) :
    ∃ U V : Set ι, H = U ∪ V ∧ Disjoint (space N U) (space N V) ∧
      M ∈ space N U ∧ Bound N U M.rank ∧ Tree N V := by
  induction t generalizing M with
  | @leaf H b =>
    by_cases hz : M = 0
    · subst M
      exact ⟨∅,H,(Set.empty_union H).symm, by simp [space],(space N ∅).zero_mem,
        empty_bound _ _,.leaf b⟩
    exact ⟨H,∅,(Set.union_empty H).symm,by simp [space],hm,
      le_trans b (Nat.add_le_add_left (positive hz) _),.leaf (empty_bound _ _)⟩
  | @join H G l r h left right =>
    rw [space_union] at hm
    obtain ⟨A,ha,B,hb,rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨U,V,rfl,uv,a,u,v⟩ := left ha
    obtain ⟨W,Z,rfl,wz,b,w,z⟩ := right hb
    rw [space_union,space_union] at h
    have uw : Disjoint (space N U) (space N W) := h.mono le_sup_left le_sup_left
    have vz : Disjoint (space N V) (space N Z) := h.mono le_sup_right le_sup_right
    refine ⟨U ∪ W,V ∪ Z,?_,?_,?_,merge uw a b u w,.join v z vz⟩
    · ext i
      simp only [Set.mem_union]
      tauto
    · rw [space_union,space_union]
      exact regroup uv wz h
    · rw [space_union]
      exact Submodule.mem_sup.mpr ⟨A,a,B,b,rfl⟩

end Sic4.DyadSplit
