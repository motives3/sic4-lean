import Sic4.MixedArc
import Sic4.MixedCenter
import Sic4.MixedContact

/-! The case of an independent mixed piece. A two-sided exterior contact
fixes the two axes. The other three classes are selected by actual arcs. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- A label with no outgoing edge to H cannot reach a label with no
incoming edge from H. The latter column is in the span of the H columns. -/
private theorem void_gap (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H)
    {i j : ι} (zi : ∀ x ∈ H, N i x = 0) (zj : ∀ x ∈ H, N x j = 0) : N i j = 0 := by
  have sub : cols N H ≤ LinearMap.ker (LinearMap.proj i : (ι → F) →ₗ[F] F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact zi x hx
  exact sub (void_cols h dr dc ind zj)

set_option maxHeartbeats 800000 in
theorem MixedPlane.impossible (m : MixedPlane N H) (h : Restrictions N) : False := by
  have ind := m.independent h
  have info := m
  obtain ⟨_,_,_,mom,dr,dc,_⟩ := info
  obtain ⟨p,⟨t,ht,pt⟩,⟨s,hs,sp⟩⟩ := void_both h dr dc ind
  have eq (x) (_ : x ∈ H) : N p x * N x p = 0 := by
    by_cases e : N p x = 0
    · rw [e,zero_mul]
    rw [h.oriented e,mul_zero]
  let I := {i | N i s ≠ 0}
  let O := {o | N t o ≠ 0}
  let M := both N H
  obtain ⟨in0,out0,ci,ro⟩ := m.wings h hs ht pt sp eq
    (fun _ hx => ind hx hs) (fun _ hx => ind ht hx)
  obtain ⟨i,hi⟩ := h.col s
  obtain ⟨o,ho⟩ := h.row t
  have zs (j : ι) (hj : j ∈ M) : N j s = 0 := by
    obtain ⟨x,hx,xj⟩ := hj.2
    exact of_not_not fun e => xj (in0 j e x hx)
  have zt (j : ι) (hj : j ∈ M) : N t j = 0 := by
    obtain ⟨x,hx,jx⟩ := hj.1
    exact of_not_not fun e => jx (out0 j e x hx)
  have im : Independent N M := both_independent h dr dc ind hs ht zs zt
  have pm : p ∈ M := ⟨⟨t,ht,pt⟩,⟨s,hs,sp⟩⟩
  let L := {x ∈ H | N i x ≠ 0 ∧ N x o ≠ 0}
  have active : L.Nonempty := by
    by_contra ht'
    have hz (x) (hx : x ∈ H) : N i x * N x o = 0 := by
      by_contra ne
      exact ht' ⟨x,hx,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
    have mem := m.cross_mem ht hs pt sp eq hs ht (by rw [h.oriented sp,zero_mul])
    exact mul_ne_zero hi ho (space_in_ker hz mem)
  have left : Flat N I H := by
    intro x hx y hy a ha b hb
    exact (void_flat h dr dc ind (in0 x hx) (in0 y hy) ⟨s,hs,hx⟩ ⟨s,hs,hy⟩).2 a ha b hb
  have right : Flat N H O := by
    intro a ha b hb x hx y hy
    have z := (void_flat h.transposed dc dr ind.transposed (i:=x) (j:=y)
      (out0 x hx) (out0 y hy) ⟨t,ht,hx⟩ ⟨t,ht,hy⟩).2 a ha b hb
    exact z.trans (mul_comm _ _)
  have a : Rectangle N O M := by
    refine ⟨rows_flat ro,?_⟩
    intro x hx y hy
    exact void_hit h.transposed dc dr ind.transposed ht (i:=x) (m:=y)
      (out0 x hx) hx (zt y hy) hy.2
  have b : Rectangle N M I := by
    refine ⟨cols_flat ci,?_⟩
    intro x hx y hy
    exact void_hit h dr dc ind hs (in0 y hy) hy (zs x hx) hx.1
  have c : Rectangle N I L := by
    refine ⟨fun _ hx _ hy _ hu _ hv => left hx hy hu.1 hv.1, ?_⟩
    intro x hx y hy
    exact left_ne_zero_of_mul ((left hx (show i ∈ I from hi) hy.1 hs).trans_ne
      (mul_ne_zero hx hy.2.1))
  have d : Rectangle N L O := by
    refine ⟨fun _ hx _ hy _ hu _ hv => right hx.1 hy.1 hu hv, ?_⟩
    intro x hx y hy
    exact left_ne_zero_of_mul ((right hx.1 ht hy (show o ∈ O from ho)).trans_ne
      (mul_ne_zero hx.2.2 hy))
  apply cycle_contra h ⟨o,ho⟩ ⟨p,pm⟩ ⟨i,hi⟩ active (row_independent h ro)
    im (col_independent h ci) (fun _ u _ v => ind u.1 v.1) a b c d
  · apply Localizes.transfer _ h.moments
    refine ⟨Set.subset_univ _, ?_⟩
    intro x hx y hy j _ xj jy
    constructor
    · by_contra! no
      exact jy (void_gap h dr dc ind no (in0 y hy))
    · by_contra! no
      exact xj (void_gap h dr dc ind (out0 x hx) no)
  · apply Localizes.transfer _ h.moments
    refine ⟨Set.subset_univ _, ?_⟩
    intro x hx y hy j _ xj jy
    intro e
    have jm := void_select h dr dc ind hs (in0 i hi) hi (j:=j) ⟨y,hy.1,jy⟩ e
    exact xj (im hx jm)
  · apply Localizes.transfer _ mom
    refine ⟨fun _ hj => hj.1, ?_⟩
    intro x hx y hy j hj xj jy
    refine ⟨hj,?_,?_⟩
    · exact right_ne_zero_of_mul ((left hx (show i ∈ I from hi) hs hj).trans_ne
        (mul_ne_zero xj hi))
    · exact left_ne_zero_of_mul ((right hj ht (show o ∈ O from ho) hy).trans_ne
        (mul_ne_zero jy ho))
  · apply Localizes.transfer _ h.moments
    refine ⟨Set.subset_univ _, ?_⟩
    intro x hx y hy j _ xj jy
    intro e
    have jm := void_select h.transposed dc dr ind.transposed ht (i:=o) (j:=j)
      (out0 o ho) ho ⟨x,hx.1,xj⟩ e
    exact jy (im ⟨jm.2,jm.1⟩ hy)

end Sic4.DyadSplit
