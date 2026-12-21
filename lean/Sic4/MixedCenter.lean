import Sic4.MixedVoid
import Sic4.MixedAxes

/-! Labels with arcs in both directions between themselves and an independent plane. -/

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

def both (N : Matrix ι ι F) (H : Set ι) : Set ι :=
  {x | (∃ i ∈ H, N x i ≠ 0) ∧ (∃ j ∈ H, N j x ≠ 0)}

/-- Two nonzero restrictions vanishing at a common label are related by
a nonzero scalar, which can be recovered at any nonzero coordinate. -/
private theorem axis_factor (h : Restrictions N) (dc : finrank F (cols N H) = 2)
    {s x y : ι} (hs : s ∈ H) (zx : N x s = 0) (zy : N y s = 0)
    (nx : ∃ i ∈ H, N x i ≠ 0) (ny : ∃ i ∈ H, N y i ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ ∀ i ∈ H, N y i = a * N x i := by
  obtain ⟨i,hi,hx⟩ := nx
  obtain ⟨j,hj,hy⟩ := ny
  have nz : N y i ≠ 0 := right_ne_zero_of_mul
    ((axis_restrict dc hs h zx zy hi hj).symm.trans_ne (mul_ne_zero hx hy))
  refine ⟨N y i / N x i,div_ne_zero nz hx,fun k hk => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm (N y k),mul_comm (N y i)]
  exact axis_restrict dc hs h zx zy hi hk

/-- Common vanishing coordinates on the two sides rule out all arcs
within the set of labels meeting H in both directions. -/
theorem both_independent (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H) {s t : ι}
    (hs : s ∈ H) (ht : t ∈ H) (zs : ∀ i ∈ both N H, N i s = 0)
    (zt : ∀ i ∈ both N H, N t i = 0) : Independent N (both N H) := by
  intro x hx y hy
  obtain ⟨a,na,row⟩ := axis_factor h dc hs (zs x hx) (zs y hy) hx.1 hy.1
  obtain ⟨b,nb,col⟩ := axis_factor h.transposed dr ht (zt x hx) (zt y hy) hx.2 hy.2
  exact void_pair h dr dc ind na nb row col

/-- If a label receiving no arcs from H hits s, any label hitting H
but missing s must receive an arc from H. -/
theorem void_select (h : Restrictions N) (dr : finrank F (rows N H) = 2)
    (dc : finrank F (cols N H) = 2) (ind : Independent N H) {s i j : ι}
    (hs : s ∈ H) (zi : ∀ x ∈ H, N x i = 0) (hit : N i s ≠ 0)
    (out : ∃ x ∈ H, N j x ≠ 0) (miss : N j s = 0) : j ∈ both N H := by
  refine ⟨out,?_⟩
  by_contra hn
  have zj : ∀ x ∈ H, N x j = 0 := fun x hx => by
    by_contra e
    exact hn ⟨x,hx,e⟩
  have flat := (void_flat h dr dc ind zi zj ⟨s,hs,hit⟩ out).2
  obtain ⟨x,hx,e⟩ := out
  have eq := flat s hs x hx
  rw [miss, mul_zero] at eq
  exact mul_ne_zero hit e eq

end Sic4.DyadSplit
