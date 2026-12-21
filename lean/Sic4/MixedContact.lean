import Sic4.MixedNormal
import Sic4.MixedVoid

/-! Contacts with an independent set whose two factor ranks equal two. -/

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- Some label both sends an arc into H and receives an arc from H.
Otherwise all columns indexed by H would lie on one line. -/
theorem void_both (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H) :
    ∃ t, (∃ x ∈ H, N t x ≠ 0) ∧ (∃ y ∈ H, N y t ≠ 0) := by
  by_contra none
  have zero {t : ι} (ht : ∃ x ∈ H, N t x ≠ 0) : ∀ y ∈ H, N y t = 0 := by
    intro y hy
    by_contra e
    exact none ⟨t,ht,y,hy,e⟩
  have hn : H.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, cols, Set.image_empty,
      Submodule.span_empty, finrank_bot] at dc
    omega
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := h.col x
  have ni : ∃ y ∈ H, N i y ≠ 0 := ⟨x,hx,hi⟩
  have nx : N.col x ≠ 0 := fun e => hi (congrFun e i)
  have line : cols N H ≤ Submodule.span F {N.col x} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨N i y / N i x, ?_⟩
    funext j
    change N i y / N i x * N j x = N j y
    rw [div_mul_eq_mul_div, div_eq_iff hi, mul_comm (N j y)]
    by_cases nj : ∃ z ∈ H, N j z ≠ 0
    · exact ((void_flat h dr dc ind (zero ni) (zero nj) ni nj).2 x hx y hy).symm
    · push_neg at nj
      rw [nj x hx, nj y hy, mul_zero, mul_zero]
  have bound := Submodule.finrank_mono line
  rw [dc, finrank_span_singleton nx] at bound
  omega

/-- If m points into H but misses s, it must point to a label i that
points to s and receives no arc from H. -/
theorem void_hit (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H) {s i m : ι}
    (hs : s ∈ H) (zi : ∀ a ∈ H, N a i = 0) (nz : N i s ≠ 0) (ms : N m s = 0)
    (out : ∃ a ∈ H, N m a ≠ 0) : N m i ≠ 0 := by
  intro mi
  have ci := void_cols h dr dc ind zi
  have cs : N.col s ∈ cols N H := Submodule.subset_span ⟨s,hs,rfl⟩
  obtain ⟨d,hd⟩ := void_line h dc out ci mi cs ms
  have eq : d * N i i = N i s := congrFun hd i
  have diag : N i i = 0 := by
    by_contra e
    exact e (h.oriented e)
  rw [diag,mul_zero] at eq
  exact nz eq.symm

end Sic4.DyadSplit
