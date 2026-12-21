import Sic4.DyadMixed

/-! A coordinate cutting out the dyad span of a mixed plane. -/

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- All cross products lie in the image of the tensor product of the
two factor spaces, each of dimension two. -/
private theorem cross_space (m : MixedPlane N H) :
    ∃ T : Submodule F (Matrix ι ι F), finrank F T ≤ 4 ∧
      ∀ x ∈ H, ∀ y ∈ H, vecMulVec (N.col x) (N.row y) ∈ T := by
  obtain ⟨_,_,_,_,hr,hc,_⟩ := m
  let L : cols N H →ₗ[F] rows N H →ₗ[F] Matrix ι ι F :=
    (vecMulVecBilin F F).compl₁₂ (cols N H).subtype (rows N H).subtype
  refine ⟨LinearMap.range (TensorProduct.lift L), ?_, ?_⟩
  · apply (TensorProduct.lift L).finrank_range_le.trans
    rw [Module.finrank_tensorProduct, hc, hr]
  · intro x hx y hy
    let c : cols N H := ⟨N.col x, Submodule.subset_span ⟨x,hx,rfl⟩⟩
    let r : rows N H := ⟨N.row y, Submodule.subset_span ⟨y,hy,rfl⟩⟩
    refine ⟨TensorProduct.tmul F c r, ?_⟩
    rw [TensorProduct.lift.tmul]
    rfl

omit [Fintype ι] in
/-- An entry vanishing on each generating dyad vanishes on their span. -/
theorem space_in_ker {i j : ι} (z : ∀ x ∈ H, N i x * N x j = 0) :
    space N H ≤ LinearMap.ker (entryLinearMap F F i j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact z x hx

/-- If an entry vanishes on the dyads but not on all cross products,
its kernel within their ambient space is exactly the dyad span. -/
theorem MixedPlane.cross_mem (m : MixedPlane N H) {i j a b : ι}
    (ha : a ∈ H) (hb : b ∈ H) (ia : N i a ≠ 0) (bj : N b j ≠ 0)
    (zero : ∀ x ∈ H, N i x * N x j = 0) {x y : ι} (hx : x ∈ H) (hy : y ∈ H)
    (z : N i x * N y j = 0) : vecMulVec (N.col x) (N.row y) ∈ space N H := by
  obtain ⟨T,dim,cross⟩ := cross_space m
  let K := LinearMap.ker (entryLinearMap F F i j)
  have sub : space N H ≤ T ⊓ K := by
    refine le_inf ?_ (space_in_ker zero)
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact cross t ht t ht
  have strict : T ⊓ K < T := by
    refine lt_of_le_not_ge inf_le_left fun big => ?_
    exact mul_ne_zero ia bj (big (cross a ha b hb)).2
  have eq : space N H = T ⊓ K := by
    apply Submodule.eq_of_le_of_finrank_le sub
    have bound := Submodule.finrank_lt_finrank_of_lt strict
    obtain ⟨_,_,_,_,_,_,rank⟩ := m
    omega
  rw [eq]
  exact ⟨cross x hx y hy,z⟩

/-- Every cross product in the dyad span has zero diagonal by orientation. -/
theorem MixedPlane.normal (m : MixedPlane N H) (h : Restrictions N) {i j a b : ι}
    (ha : a ∈ H) (hb : b ∈ H) (ia : N i a ≠ 0) (bj : N b j ≠ 0)
    (zero : ∀ x ∈ H, N i x * N x j = 0) {x y : ι} (hx : x ∈ H) (hy : y ∈ H)
    (z : N i x * N y j = 0) (u : ι) : N u x * N y u = 0 := by
  have diag : space N H ≤ LinearMap.ker (entryLinearMap F F u u) := by
    apply space_in_ker
    intro t _
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun ne => h.oriented ne)
  exact diag (m.cross_mem ha hb ia bj zero hx hy z)

end Sic4.DyadSplit
