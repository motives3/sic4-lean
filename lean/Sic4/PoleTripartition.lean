import Sic4.PoleTriangleColors
import Sic4.PoleTriangleResidual

/-!
A rank-four oriented support with a triangle and no quadrangle has a
cyclic partition. Two consecutive rectangles have rank one and full
support. A nonzero residual entry detects a minor in the third rectangle.
-/

namespace Sic4.PolePartition

open Matrix
open scoped Classical

variable {ι 𝕜 : Type} [Field 𝕜] [Fintype ι] {N : Matrix ι ι 𝕜}

/-- With active rows and columns the nonzero residual singles out the
unique nonflat rectangle. Rotate the colors to put it between A and B. -/
theorem tripartite_of_no_quad
    (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
    (rk : N.rank = 4) (tri : PoleCycles.Triangle N) (nq : ¬PoleCycles.Quadrangle N) :
    ∃ A B C : Set ι, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint B C ∧ Disjoint C A ∧
      Independent N A ∧ Independent N B ∧ Independent N C ∧
      Rectangle N B C ∧ Rectangle N C A ∧ ¬Flat N A B ∧
      Localizes N Set.univ A B C ∧ Localizes N Set.univ B C A ∧ Localizes N Set.univ C A B := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  let t : Fin 3 → ι := ![a,b,c]
  have arc (i) : N (t i) (t (i+1)) ≠ 0 := by
    fin_cases i <;> first | exact ab | exact bc | exact ca
  obtain ⟨R,expansion,flat⟩ := triangle_residual oriented rk.le t arc
  obtain ⟨f,ft,advance⟩ := colors_of_residual oriented row col nq t arc R expansion flat
  let D (i : Fin 3) : Set ι := {x | f x = i}
  have ht (i) : t i ∈ D i := ft i
  have occupied (i) : (D i).Nonempty := ⟨_,ht i⟩
  have step {i x y} (hx : x ∈ D i) (e : N x y ≠ 0) : y ∈ D (i+1) :=
    (advance e).trans (congrArg (· + 1) hx)
  have sep (i) : Disjoint (D i) (D (i+1)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (show ∀ i : Fin 3, i ≠ i+1 by decide) i (Eq.trans (Eq.symm hx) hy)
  have indep (i) : Independent N (D i) := by
    intro x hx y hy
    by_contra e
    exact Set.disjoint_left.mp (sep i) hy (step hx e)
  have loc (i k) : Localizes N Set.univ (D i) (D (i+1)) (D k) :=
    ⟨Set.subset_univ _, fun _ hx _ _ _ _ e _ => step hx e⟩
  -- In each color class only one pivot can contribute.
  have compressed {i x} (hx : x ∈ D i) (y) :
      N x y = N x (t (i+1)) / N (t i) (t (i+1)) * N (t i) y + R x y := by
    rw [expansion, Finset.sum_eq_single i]
    · intro k _ hki
      have zero : N x (t (k+1)) = 0 := by
        by_contra e
        exact hki (add_right_cancel ((ft _).symm.trans (step hx e)))
      rw [zero,zero_div,zero_mul]
    · simp
  have residual_step {x y} (r : R x y ≠ 0) : f y = f x + 1 := by
    by_contra h
    have e : N x y = 0 := by
      by_contra hn
      exact h (advance hn)
    have z : N (t (f x)) y = 0 := by
      by_contra hn
      exact h (step (ht (f x)) hn)
    have eq := compressed (x:=x) (i:=f x) rfl y
    rw [e,z,mul_zero,zero_add] at eq
    exact r eq.symm
  -- A zero residual would factor N through three columns.
  have witness : ∃ u v, R u v ≠ 0 := by
    by_contra! hz
    let X : Matrix ι (Fin 3) 𝕜 := Matrix.of fun x i => N x (t (i+1)) / N (t i) (t (i+1))
    let Y : Matrix (Fin 3) ι 𝕜 := Matrix.of fun i y => N (t i) y
    have fac : N = X * Y := by
      ext x y
      rw [expansion, hz, add_zero, Matrix.mul_apply]
      rfl
    have small : N.rank ≤ 3 := by
      rw [fac]
      exact (rank_mul_le_left X Y).trans (X.rank_le_card_width.trans_eq (Fintype.card_fin _))
    rw [rk] at small
    exact (by decide : ¬ 4 ≤ 3) small
  obtain ⟨u,v,r⟩ := witness
  let d := f u
  have hu : u ∈ D d := rfl
  have hv : v ∈ D (d+1) := residual_step r
  have exceptional : ¬Flat N (D d) (D (d+1)) := by
    intro h
    have he := (eq_div_iff (arc d)).mpr (h hu (ht d) hv (ht (d+1)))
    have eq := compressed hu v
    rw [div_mul_eq_mul_div, ← he] at eq
    exact r (add_eq_left.mp eq.symm)
  -- A nonzero entry in another residual row forces the same target v,
  -- so the entire row has source color d.
  have factor {i} (hi : i ≠ d) {x} (hx : x ∈ D i) (y) :
      N x y = N x (t (i+1)) / N (t i) (t (i+1)) * N (t i) y := by
    have zero : R x y = 0 := by
      by_contra h
      have xv := right_ne_zero_of_mul ((flat u v x y).symm.trans_ne (mul_ne_zero r h))
      exact hi (Eq.trans (Eq.symm hx) (add_right_cancel ((residual_step xv).symm.trans hv)))
    rw [compressed hx y,zero,add_zero]
  have rect {i} (hi : i ≠ d) : Rectangle N (D i) (D (i+1)) := by
    constructor
    · intro x hx z hz y _ w _
      rw [factor hi hx y, factor hi hz w, factor hi hx w, factor hi hz y]
      ring
    · intro x hx y hy
      obtain ⟨w,ew⟩ := row x
      obtain ⟨z,ez⟩ := col y
      have hz : z ∈ D i := add_right_cancel ((advance ez).symm.trans hy)
      rw [factor hi hx w] at ew
      rw [factor hi hz y] at ez
      rw [factor hi hx y]
      exact mul_ne_zero (left_ne_zero_of_mul ew) (right_ne_zero_of_mul ez)
  have cyc := (show ∀ i : Fin 3, i+1+1+1 = i by decide) d
  have next := (show ∀ i : Fin 3, i+1 ≠ i by decide) d
  have last := (show ∀ i : Fin 3, i+1+1 ≠ i by decide) d
  refine ⟨D d,D (d+1),D (d+1+1),occupied _,occupied _,occupied _,sep _,sep _,?_,
    indep _,indep _,indep _,rect next,?_,exceptional,loc _ _,loc _ _,?_⟩
  · simpa only [cyc] using sep (d+1+1)
  · simpa only [cyc] using rect last
  · simpa only [cyc] using loc (d+1+1) (d+1)

end Sic4.PolePartition
