import Sic4.MixedNormal
import Sic4.MixedKernel

/-! Four consecutive full rectangles and one-dimensional families of
columns or rows. These tools apply to both possible internal pairings. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H A B C D : Set ι}

theorem cycle_contra (h : Restrictions N)
    (a : A.Nonempty) (b : B.Nonempty) (c : C.Nonempty) (d : D.Nonempty)
    (ia : Independent N A) (ib : Independent N B) (ic : Independent N C) (id : Independent N D)
    (ab : Rectangle N A B) (bc : Rectangle N B C) (cd : Rectangle N C D) (da : Rectangle N D A)
    (mb : LocalMoments N A B C) (mc : LocalMoments N B C D)
    (md : LocalMoments N C D A) (ma : LocalMoments N D A B) : False := by
  have adj {U W : Set ι} (r : Rectangle N U W) : Disjoint U W := by
    refine Set.disjoint_left.mpr fun _ hu hw => ?_
    exact r.2 hu hw (h.oriented (r.2 hu hw))
  have opp {U W Z : Set ι} (w : W.Nonempty) (r : Rectangle N U W) (s : Rectangle N W Z) :
      Disjoint U Z := by
    obtain ⟨j,hj⟩ := w
    exact Set.disjoint_left.mpr fun _ hu hz => s.2 hj hz (h.oriented (r.2 hu hj))
  exact h.exclude (U:=A) (W:=B) (Z:=C) (T:=D)
    ⟨⟨a,b,c,d⟩,⟨adj ab,opp b ab bc,(adj da).symm,adj bc,opp c bc cd,adj cd⟩,
      ⟨ia,ib,ic,id⟩,⟨ab,bc,cd,da⟩,⟨mb,mc,md,ma⟩⟩

omit [Fintype ι] in
theorem turn_flat (r : Flat N A B) : Flat Nᵀ B A :=
  fun _ hi _ hj _ hx _ hy => (r hx hy hi hj).trans (mul_comm _ _)

omit [Fintype ι] in
theorem rows_flat (r : Flat N A Set.univ) : Flat N A B :=
  fun _ hi _ hj _ _ _ _ => r hi hj (Set.mem_univ _) (Set.mem_univ _)

omit [Fintype ι] in
theorem cols_flat (r : Flat N Set.univ B) : Flat N A B :=
  fun _ _ _ _ _ hx _ hy => r (Set.mem_univ _) (Set.mem_univ _) hx hy

theorem same_row (h : Restrictions N) (r : Flat N A Set.univ)
    {i j x : ι} (hi : i ∈ A) (hj : j ∈ A) (e : N i x ≠ 0) : N j x ≠ 0 := by
  obtain ⟨y,hy⟩ := h.row j
  have eq := r hi hj (Set.mem_univ x) (Set.mem_univ y)
  exact right_ne_zero_of_mul (eq.symm.trans_ne (mul_ne_zero e hy))

theorem same_col (h : Restrictions N) (r : Flat N Set.univ A)
    {i j x : ι} (hi : i ∈ A) (hj : j ∈ A) (e : N x i ≠ 0) : N x j ≠ 0 :=
  same_row h.transposed (turn_flat r) hi hj e

theorem row_independent (h : Restrictions N) (r : Flat N A Set.univ) : Independent N A := by
  intro i hi j hj
  by_contra e
  have loop := same_row h r hi hj e
  exact loop (h.oriented loop)

theorem col_independent (h : Restrictions N) (r : Flat N Set.univ A) : Independent N A :=
  fun _ hi _ hj => row_independent h.transposed (turn_flat r) hj hi

theorem row_col_rect (h : Restrictions N) (r : Flat N A Set.univ) (c : Flat N Set.univ B)
    {i j : ι} (hi : i ∈ A) (hj : j ∈ B) (e : N i j ≠ 0) : Rectangle N A B :=
  ⟨rows_flat r, fun _ hx _ hy => same_col h c hj hy (same_row h r hi hx e)⟩

/-- Two selected labels of H determine exterior classes on either side.
The hypothesis on coordinate products is the normal equation of the dyads. -/
theorem MixedPlane.wings (m : MixedPlane N H) (h : Restrictions N)
    {p q s t : ι} (hs : s ∈ H) (ht : t ∈ H) (pt : N p t ≠ 0) (sq : N s q ≠ 0)
    (eq : ∀ x ∈ H, N p x * N x q = 0)
    (zs : ∀ x ∈ H, N x s = 0) (zt : ∀ x ∈ H, N t x = 0) :
    let I := {i | N i s ≠ 0}
    let O := {o | N t o ≠ 0}
    (∀ i ∈ I, ∀ x ∈ H, N x i = 0) ∧ (∀ o ∈ O, ∀ x ∈ H, N o x = 0) ∧
    Flat N Set.univ I ∧ Flat N O Set.univ := by
  intro I O
  have ps := (mul_eq_zero.mp (eq s hs)).resolve_right sq
  have tq := (mul_eq_zero.mp (eq t ht)).resolve_left pt
  have in0 (i) (hi : i ∈ I) (x) (hx : x ∈ H) : N x i = 0 :=
    (mul_eq_zero.mp (m.normal h ht hs pt sq eq hs hx (by rw [ps,zero_mul]) i)).resolve_left hi
  have out0 (o) (ho : o ∈ O) (x) (hx : x ∈ H) : N o x = 0 :=
    (mul_eq_zero.mp (m.normal h ht hs pt sq eq hx ht (by rw [tq,mul_zero]) o)).resolve_right ho
  obtain ⟨_,_,_,_,dr,dc,_⟩ := m
  have dual : finrank F (rows Nᵀ H) = 2 := dc
  refine ⟨in0,out0,?_,?_⟩
  · intro x _ y _ i hi j hj
    exact kernel_flat h dr zs (in0 i hi) (in0 j hj) hi hj x y
  · intro i hi j hj x _ y _
    exact (kernel_flat h.transposed dual (s:=t) zt (out0 i hi) (out0 j hj) hi hj x y).trans
      (mul_comm _ _)

end Sic4.DyadSplit
