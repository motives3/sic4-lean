import Sic4.DyadMixed

/-! Coordinate kernels of a two-dimensional row space inside a rank-four matrix. -/

namespace Sic4.DyadSplit

open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

omit [Fintype ι] in
private theorem all_rows (N : Matrix ι ι F) (a : ι) : N.row a ∈ rows N Set.univ :=
  Submodule.subset_span ⟨a, Set.mem_univ _, rfl⟩

omit [Fintype ι] in
private theorem vanishes {j : ι} (z : ∀ a ∈ H, N a j = 0)
    {x : ι → F} (hx : x ∈ rows N H) : x j = 0 := by
  have incl : rows N H ≤ LinearMap.ker (LinearMap.proj j : (ι → F) →ₗ[F] F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact z a ha
  exact incl hx

private theorem diagonal_zero (h : Restrictions N) (i : ι) : N i i = 0 := by
  by_contra e
  exact e (h.oriented e)

/-- In the global row span, vanishing at i cuts the dimension by one.
The row at i then witnesses a further strict drop on imposing zero at s. -/
private theorem joint_kernel (h : Restrictions N) (d : finrank F (rows N H) = 2)
    {s i : ι} (zs : ∀ a ∈ H, N a s = 0) (zi : ∀ a ∈ H, N a i = 0)
    (is' : N i s ≠ 0) {w : ι → F} (hw : w ∈ rows N Set.univ)
    (ws : w s = 0) (wi : w i = 0) : w ∈ rows N H := by
  let Z (t : ι) := LinearMap.ker (LinearMap.proj t : (ι → F) →ₗ[F] F)
  let V := rows N Set.univ
  let U := V ⊓ Z i
  let W := U ⊓ Z s
  have dim : finrank F V = 4 := by
    rw [show V = rows N Set.univ from rfl, rows, Set.image_univ,
      ← rank_eq_finrank_span_row, h.rank]
  have uv : U < V := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro rev
    obtain ⟨a, ha⟩ := h.col i
    exact ha (rev (all_rows N a)).2
  have wu : W < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro rev
    have mem : N.row i ∈ U := ⟨all_rows N i, diagonal_zero h i⟩
    exact is' (rev mem).2
  have sub : rows N H ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨all_rows N a, zi a ha⟩, zs a ha⟩
  have eq : rows N H = W := by
    apply Submodule.eq_of_le_of_finrank_le sub
    have u := Submodule.finrank_lt_finrank_of_lt uv
    have v := Submodule.finrank_lt_finrank_of_lt wu
    omega
  rw [eq]
  exact ⟨⟨hw, wi⟩, ws⟩

theorem kernel_span (h : Restrictions N) (d : finrank F (rows N H) = 2)
    {s i o : ι} (zs : ∀ a ∈ H, N a s = 0) (zi : ∀ a ∈ H, N a i = 0)
    (is' : N i s ≠ 0) (os : N o s = 0) (oi : N o i = 0) : N.row o ∈ rows N H :=
  joint_kernel h d zs zi is' (all_rows N o) os oi

private theorem flat_of_zero (h : Restrictions N) (d : finrank F (rows N H) = 2)
    {s i j : ι} (zs : ∀ a ∈ H, N a s = 0) (zi : ∀ a ∈ H, N a i = 0)
    (zj : ∀ a ∈ H, N a j = 0) (is' : N i s ≠ 0) (ij : N i j = 0) (u v : ι) :
    N u i * N v j = N u j * N v i := by
  let V := rows N Set.univ
  let w := N u i • N.row v - N v i • N.row u
  have hw : w ∈ V := V.sub_mem (V.smul_mem _ (all_rows N v)) (V.smul_mem _ (all_rows N u))
  have wi : w i = 0 := sub_eq_zero.mpr (mul_comm (N u i) (N v i))
  -- Subtract a multiple of row i to kill the s-coordinate while preserving zero at i.
  have mem : N i s • w - w s • N.row i ∈ rows N H := by
    apply joint_kernel h d zs zi is'
    · exact V.sub_mem (V.smul_mem _ hw) (V.smul_mem _ (all_rows N i))
    · exact sub_eq_zero.mpr (mul_comm (N i s) (w s))
    · change N i s * w i - w s * N i i = 0
      rw [wi, diagonal_zero h i, mul_zero, mul_zero, sub_zero]
  have e := vanishes zj mem
  change N i s * w j - w s * N i j = 0 at e
  rw [ij, mul_zero, sub_zero] at e
  have z : w j = 0 := (mul_eq_zero.mp e).resolve_left is'
  exact (sub_eq_zero.mp z).trans (mul_comm (N v i) (N u j))

/-- Among columns annihilated by H, the labels pointing to a fixed
annihilated column have proportional columns. -/
theorem kernel_flat (h : Restrictions N) (d : finrank F (rows N H) = 2)
    {s i j : ι} (zs : ∀ a ∈ H, N a s = 0) (zi : ∀ a ∈ H, N a i = 0)
    (zj : ∀ a ∈ H, N a j = 0) (is' : N i s ≠ 0) (js : N j s ≠ 0) (u v : ι) :
    N u i * N v j = N u j * N v i := by
  by_cases ij : N i j = 0
  · exact flat_of_zero h d zs zi zj is' ij u v
  · exact (flat_of_zero h d zs zj zi js (h.oriented ij) u v).symm

end Sic4.DyadSplit
