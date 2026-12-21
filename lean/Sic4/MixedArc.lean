import Sic4.MixedWings
import Sic4.MixedAxes

/-! A mixed piece cannot contain an arc. One such arc selects two
internal families and two exterior families, producing four rectangles. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

theorem MixedPlane.independent (m : MixedPlane N H) (h : Restrictions N) :
    Independent N H := by
  intro s hs t ht
  by_contra st
  have data := m
  obtain ⟨_,_,_,mom,dr,dc,_⟩ := data
  have diag (x) : N x x = 0 := by
    by_contra hn
    exact hn (h.oriented hn)
  have f := inside_flat h dr mom
  have zs (x) (hx : x ∈ H) : N x s = 0 := by
    have e := f hs hx ht hs
    rw [diag,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left st
  have zt (x) (hx : x ∈ H) : N t x = 0 := by
    have e := f hs ht ht hx
    rw [diag,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left st
  have z (x) (hx : x ∈ H) : N s x * N x t = 0 := by
    have e := f hs hx hx ht
    rw [diag,mul_zero] at e
    exact e
  let S := {x ∈ H | N x t ≠ 0}
  let T := {x ∈ H | N s x ≠ 0}
  let I := {i | N i s ≠ 0}
  let O := {o | N t o ≠ 0}
  obtain ⟨in0,out0,ci,ro⟩ := m.wings h hs ht st st z zs zt
  have sin : s ∈ S := ⟨hs,st⟩
  have tin : t ∈ T := ⟨ht,st⟩
  have cs : Flat N Set.univ S := by
    intro a _ b _ x hx y hy
    have zx := (mul_eq_zero.mp (z x hx.1)).resolve_right hx.2
    have zy := (mul_eq_zero.mp (z y hy.1)).resolve_right hy.2
    have e := axis_flat (N:=Nᵀ) dc ht s st
      (i:=x) (j:=y) (Submodule.subset_span ⟨x,hx.1,rfl⟩) (Submodule.subset_span ⟨y,hy.1,rfl⟩)
      zx zy a b
    exact e.trans (mul_comm _ _)
  have rt : Flat N T Set.univ := by
    intro x hx y hy a _ b _
    exact axis_flat dr hs t st (i:=x) (j:=y)
      (Submodule.subset_span ⟨x,hx.1,rfl⟩) (Submodule.subset_span ⟨y,hy.1,rfl⟩)
      ((mul_eq_zero.mp (z x hx.1)).resolve_left hx.2)
      ((mul_eq_zero.mp (z y hy.1)).resolve_left hy.2) a b
  obtain ⟨i,hi⟩ := h.col s
  obtain ⟨o,ho⟩ := h.row t
  have oi : N o i ≠ 0 := by
    intro e
    have om := kernel_span h dr zs (in0 i hi) hi (out0 o ho s hs) e
    obtain ⟨w,ow⟩ := h.row o
    have hv := axis_flat dr hs t st (i:=o) (j:=t) om
      (Submodule.subset_span ⟨t,ht,rfl⟩) (out0 o ho t ht) (diag t) w o
    rw [diag,zero_mul] at hv
    exact mul_ne_zero ow ho hv
  have a : Rectangle N O I := row_col_rect h ro ci (i:=o) (j:=i) ho hi oi
  have b : Rectangle N I S :=
    ⟨cols_flat cs, fun _ hj _ hx => same_col h cs sin hx hj⟩
  have c : Rectangle N S T := by
    refine ⟨fun _ hx _ hy _ hu _ hv => f hx.1 hy.1 hu.1 hv.1, ?_⟩
    intro x hx y hy
    exact left_ne_zero_of_mul ((f hx.1 hs hy.1 ht).trans_ne (mul_ne_zero hx.2 hy.2))
  have d : Rectangle N T O :=
    ⟨rows_flat rt, fun _ hx _ hj => same_row h rt tin hx hj⟩
  apply cycle_contra h ⟨o,ho⟩ ⟨i,hi⟩ ⟨s,sin⟩ ⟨t,tin⟩ (row_independent h ro)
    (col_independent h ci) (col_independent h cs) (row_independent h rt) a b c d
  · apply Localizes.transfer _ h.moments
    exact ⟨Set.subset_univ _, fun _ _ _ hy _ _ _ ey => same_col h cs hy sin ey⟩
  · apply Localizes.transfer _ mom
    refine ⟨fun _ hx => hx.1, ?_⟩
    intro _ _ _ hy j hj _ e
    exact ⟨hj,left_ne_zero_of_mul ((f hj hs ht hy.1).trans_ne (mul_ne_zero e st))⟩
  · apply Localizes.transfer _ mom
    refine ⟨fun _ hx => hx.1, ?_⟩
    intro _ hx _ _ j hj e _
    exact ⟨hj,left_ne_zero_of_mul ((f hs hx.1 hj ht).trans_ne (mul_ne_zero st e))⟩
  · apply Localizes.transfer _ h.moments
    exact ⟨Set.subset_univ _, fun _ hx _ _ _ _ e _ => same_row h rt hx tin e⟩

end Sic4.DyadSplit
