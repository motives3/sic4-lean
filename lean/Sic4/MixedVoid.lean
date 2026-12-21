import Sic4.DyadMixed

/-! Vanishing columns and proportional restrictions at an independent
set of row rank and column rank two. -/

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

private theorem full_col (N : Matrix ι ι F) (i : ι) :
    N.col i ∈ LinearMap.range N.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨i,rfl⟩

private theorem loop_zero (h : Restrictions N) (i : ι) : N i i = 0 := by
  by_contra e
  exact e (h.oriented e)

/-- Restriction to H has rank two on the full column space. Its kernel
therefore has exactly the dimension of the columns indexed by H. -/
private theorem void_vector (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H)
    {w : ι → F} (hw : w ∈ LinearMap.range N.mulVecLin) (zw : ∀ i ∈ H, w i = 0) :
    w ∈ cols N H := by
  let E := LinearMap.range N.mulVecLin
  let p : (ι → F) →ₗ[F] (H → F) := LinearMap.funLeft F F Subtype.val
  let f := p.comp E.subtype
  have dim : finrank F (LinearMap.range f) = 2 := by
    have eq : (N.submatrix (Subtype.val : H → ι) id).mulVecLin = p.comp N.mulVecLin := by
      apply LinearMap.ext
      intro v
      rfl
    rw [rows_rank, Matrix.rank, eq, LinearMap.range_comp] at dr
    dsimp only [f]
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact dr
  have sub : cols N H ≤ (LinearMap.ker f).map E.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨N.col i,full_col N i⟩,LinearMap.mem_ker.mpr (funext fun j => ind j.property hi),rfl⟩
  have eq : cols N H = (LinearMap.ker f).map E.subtype := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [Submodule.finrank_map_subtype_eq]
    have total : finrank F E = 4 := h.rank
    have k := f.finrank_range_add_finrank_ker
    omega
  rw [eq]
  exact ⟨⟨w,hw⟩,LinearMap.mem_ker.mpr (funext fun i => zw i i.property),rfl⟩

theorem void_cols (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H)
    {x : ι} (hx : ∀ i ∈ H, N i x = 0) : N.col x ∈ cols N H :=
  void_vector h dr dc ind (full_col N x) hx

/-- Simultaneous proportionality of both restrictions rules out an arc. -/
theorem void_pair (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H) {x y : ι} {a b : F}
    (na : a ≠ 0) (nb : b ≠ 0) (row : ∀ i ∈ H, N y i = a * N x i)
    (col : ∀ i ∈ H, N i y = b * N i x) : N x y = 0 := by
  have diff : b⁻¹ • N.col y - N.col x ∈ cols N H := by
    apply void_vector h dr dc ind
    · exact (LinearMap.range N.mulVecLin).sub_mem
        ((LinearMap.range N.mulVecLin).smul_mem _ (full_col N y)) (full_col N x)
    · intro i hi
      change b⁻¹ * N i y - N i x = 0
      rw [col i hi, inv_mul_cancel_left₀ nb, sub_self]
  have eval : cols N H ≤ LinearMap.ker
      ((LinearMap.proj y : (ι → F) →ₗ[F] F) - a • LinearMap.proj x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact sub_eq_zero.mpr (row i hi)
  have e : b⁻¹ * N y y - N y x - a * (b⁻¹ * N x y - N x x) = 0 := eval diff
  by_contra xy
  rw [loop_zero h, loop_zero h, h.oriented xy, mul_zero, sub_zero, sub_zero,
    zero_sub, neg_eq_zero] at e
  exact mul_ne_zero na (mul_ne_zero (inv_ne_zero nb) xy) e

/-- Evaluation at s cuts the column plane in a line. A nonzero column
on this line spans the kernel. -/
theorem void_line (h : Restrictions N) (dc : finrank F (cols N H) = 2)
    {s t : ι} (ns : ∃ x ∈ H, N s x ≠ 0) (ct : N.col t ∈ cols N H) (st : N s t = 0)
    {w : ι → F} (hw : w ∈ cols N H) (z : w s = 0) : ∃ d : F, d • N.col t = w := by
  let K := cols N H ⊓ LinearMap.ker (LinearMap.proj s : (ι → F) →ₗ[F] F)
  have small : K < cols N H := by
    refine lt_of_le_not_ge inf_le_left fun big => ?_
    obtain ⟨x,hx,e⟩ := ns
    have mem : N.col x ∈ cols N H := Submodule.subset_span ⟨x,hx,rfl⟩
    exact e (big mem).2
  have nt : N.col t ≠ 0 := by
    obtain ⟨i,e⟩ := h.col t
    exact fun z => e (congrFun z i)
  have eq : Submodule.span F {N.col t} = K := by
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem (N.col t) K).mpr ⟨ct,st⟩)
    rw [finrank_span_singleton nt]
    have d := Submodule.finrank_lt_finrank_of_lt small
    omega
  apply Submodule.mem_span_singleton.mp
  rw [eq]
  exact ⟨hw,z⟩

/-- Among labels that send an arc into H and receive none from H,
both their whole columns and their rows restricted to H are proportional. -/
theorem void_flat (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H) {i j : ι}
    (zi : ∀ x ∈ H, N x i = 0) (zj : ∀ x ∈ H, N x j = 0)
    (ni : ∃ x ∈ H, N i x ≠ 0) (nj : ∃ x ∈ H, N j x ≠ 0) :
    (∀ u v, N u i * N v j = N u j * N v i) ∧
    (∀ u ∈ H, ∀ v ∈ H, N i u * N j v = N i v * N j u) := by
  have ci := void_cols h dr dc ind zi
  have cj := void_cols h dr dc ind zj
  have ij : N i j = 0 := by
    by_contra e
    obtain ⟨d,hd⟩ := void_line h dc nj ci (h.oriented e) cj (loop_zero h j)
    have eq : d * N i i = N i j := congrFun hd i
    rw [loop_zero h, mul_zero] at eq
    exact e eq.symm
  constructor
  · obtain ⟨d,hd⟩ := void_line h dc ni cj ij ci (loop_zero h i)
    have eq (u) : d * N u j = N u i := congrFun hd u
    intro u v
    rw [← eq u, ← eq v]
    ring
  · intro u hu v hv
    let w := N i u • N.col v - N i v • N.col u
    have mem : w ∈ cols N H :=
      (cols N H).sub_mem ((cols N H).smul_mem _ (Submodule.subset_span ⟨v,hv,rfl⟩))
        ((cols N H).smul_mem _ (Submodule.subset_span ⟨u,hu,rfl⟩))
    have z : w i = 0 := sub_eq_zero.mpr (mul_comm (N i u) (N i v))
    obtain ⟨d,hd⟩ := void_line h dc ni cj ij mem z
    have eq : d * N j j = w j := congrFun hd j
    rw [loop_zero h,mul_zero] at eq
    exact sub_eq_zero.mp eq.symm

end Sic4.DyadSplit
