import Sic4.MixedKernel

/-! Coordinate kernels in a two-dimensional factor span. -/

namespace Sic4.DyadSplit

open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- Two vectors in the kernel of a nonzero coordinate on a plane are dependent. -/
private theorem plane_axis {V : Submodule F (ι → F)} (d : finrank F V = 2)
    {x y z : ι → F} {v : ι} (hz : z ∈ V) (nz : z v ≠ 0)
    (hx : x ∈ V) (hy : y ∈ V) (zx : x v = 0) (zy : y v = 0) (u w : ι) :
    x u * y w = x w * y u := by
  let W := V ⊓ LinearMap.ker (LinearMap.proj v : (ι → F) →ₗ[F] F)
  have lt : W < V := lt_of_le_not_ge inf_le_left (fun rev => nz (rev hz).2)
  have low : finrank F W ≤ 1 := by
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    omega
  obtain ⟨p, hp⟩ := finrank_le_one_iff.mp low
  obtain ⟨a, ha⟩ := hp ⟨x, hx, zx⟩
  obtain ⟨b, hb⟩ := hp ⟨y, hy, zy⟩
  have ax : a • p.val = x := congrArg Subtype.val ha
  have by' : b • p.val = y := congrArg Subtype.val hb
  rw [← ax, ← by']
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem axis_flat (d : finrank F (rows N H) = 2) {s i j : ι} (hs : s ∈ H)
    (v : ι) (nz : N s v ≠ 0) (hi : N.row i ∈ rows N H) (hj : N.row j ∈ rows N H)
    (zi : N i v = 0) (zj : N j v = 0) (u w : ι) :
    N i u * N j w = N i w * N j u :=
  plane_axis d (z := N.row s) (v := v) (Submodule.subset_span ⟨s, hs, rfl⟩)
    nz hi hj zi zj u w

/-- Two row evaluations killing the same nonzero column are dependent
on the whole column plane. -/
theorem axis_restrict (d : finrank F (cols N H) = 2) {s : ι} (hs : s ∈ H)
    (h : Restrictions N) {i j : ι} (zi : N i s = 0) (zj : N j s = 0)
    {u v : ι} (hu : u ∈ H) (hv : v ∈ H) :
    N i u * N j v = N i v * N j u := by
  obtain ⟨a, ha⟩ := h.col s
  let p (k : ι) := N a s • N.col k - N a k • N.col s
  have mem {k} (hk : k ∈ H) : p k ∈ cols N H :=
    (cols N H).sub_mem
      ((cols N H).smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩))
      ((cols N H).smul_mem _ (Submodule.subset_span ⟨s, hs, rfl⟩))
  have zero (k) : p k a = 0 := sub_eq_zero.mpr (mul_comm (N a s) (N a k))
  have eq := plane_axis d (z := N.col s) (v := a) (Submodule.subset_span ⟨s, hs, rfl⟩)
    ha (mem hu) (mem hv) (zero u) (zero v) i j
  simp only [p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, transpose_apply,
    zi, zj, mul_zero, sub_zero] at eq
  apply mul_left_cancel₀ (mul_ne_zero ha ha)
  rw [mul_comm (N i v) (N j u), mul_mul_mul_comm (N a s) (N a s),
    mul_mul_mul_comm (N a s) (N a s)]
  exact eq

/-- A sink in H forces every internal two-by-two minor to vanish. -/
theorem inside_flat (h : Restrictions N) (d : finrank F (rows N H) = 2)
    (m : Moments N H) : Flat N H H := by
  intro i hi j hj u hu v hv
  have lo : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3 := by
    rw [← rows_rank, d]
    decide
  obtain ⟨s, hs, z⟩ := h.sink ⟨i, hi⟩ m lo
  exact (axis_restrict (N := Nᵀ) d hs h.transposed (z u hu) (z v hv) hi hj).trans
    (mul_comm _ _)

end Sic4.DyadSplit
