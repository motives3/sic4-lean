import Sic4.PoleStability

/-! A cover by classes of proportional rows and proportional columns
would lift every quadrangle to four full rectangles. -/

namespace Sic4.PolePartition

open Matrix
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {P : Finset (Set ι)}

private theorem flat_rows {H : Set ι}
    (rk : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 1) :
    Flat N H Set.univ := by
  intro i hi j hj x _ y _
  have hm := rowRankLE_of_rank rk ![i,j] ![x,y]
    (by intro a; fin_cases a <;> first | exact hi | exact hj)
    (fun _ => Set.mem_univ _) (by simp)
  rw [det_fin_two] at hm
  exact sub_eq_zero.mp hm

private theorem same_arc (h : Restrictions N) {H : Set ι} (f : Flat N H Set.univ)
    {i j x : ι} (hi : i ∈ H) (hj : j ∈ H) (e : N i x ≠ 0) : N j x ≠ 0 := by
  obtain ⟨y, hy⟩ := h.row j
  have eq := f hi hj (Set.mem_univ x) (Set.mem_univ y)
  exact right_ne_zero_of_mul (eq.symm.trans_ne (mul_ne_zero e hy))

/-- In a cover carrying both moments, some class has row or column rank
at least two. The four classes through a quadrangle are forced apart
by orientation, even if the cover is allowed to overlap. -/
theorem Restrictions.no_pure (h : Restrictions N) (cover : ∀ i, ∃ H ∈ P, i ∈ H)
    (each : ∀ H ∈ P, Moments N H ∧
      (N.submatrix (Subtype.val : H → ι) id).rank ≤ 1 ∧
      (N.submatrix id (Subtype.val : H → ι)).rank ≤ 1) : False := by
  have indep {H} (hH : H ∈ P) : Independent N H := by
    intro i hi j hj
    by_contra e
    have loop := same_arc h (flat_rows (each H hH).2.1) hi hj e
    exact loop (h.oriented loop)
  have rect {A B : Set ι} (hA : A ∈ P) (hB : B ∈ P)
      {a b : ι} (ha : a ∈ A) (hb : b ∈ B) (e : N a b ≠ 0) : Rectangle N A B := by
    have f := flat_rows (each A hA).2.1
    have rk := (each B hB).2.2
    rw [← rank_transpose] at rk
    have g : Flat Nᵀ B Set.univ := flat_rows rk
    refine ⟨fun _ hi _ hj x _ y _ => f hi hj (Set.mem_univ x) (Set.mem_univ y), ?_⟩
    intro i hi j hj
    exact same_arc h.transposed g hb hj (same_arc h f ha hi e)
  have adjacent {A B : Set ι} (ab : Rectangle N A B) : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    have loop := ab.2 hi hj
    exact loop (h.oriented loop)
  have opposite {A B C : Set ι} {b : ι} (hb : b ∈ B)
      (ab : Rectangle N A B) (bc : Rectangle N B C) : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    exact bc.2 hb hj (h.oriented (ab.2 hi hb))
  have localM {A B C : Set ι} (hB : B ∈ P) : LocalMoments N A B C := by
    intro i _ k _
    have m := (each B hB).1
    exact ⟨m.1 i k, by simpa only [pow_two] using m.2 i k i k⟩
  obtain ⟨a, b, c, d, ab, bc, cd, da⟩ := h.cycle
  obtain ⟨A, hA, ha⟩ := cover a
  obtain ⟨B, hB, hb⟩ := cover b
  obtain ⟨C, hC, hc⟩ := cover c
  obtain ⟨D, hD, hd⟩ := cover d
  have rab := rect hA hB ha hb ab
  have rbc := rect hB hC hb hc bc
  have rcd := rect hC hD hc hd cd
  have rda := rect hD hA hd ha da
  exact h.exclude (U := A) (W := B) (Z := C) (T := D)
    ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩,
      ⟨adjacent rab, opposite hb rab rbc, (adjacent rda).symm,
        adjacent rbc, opposite hc rbc rcd, adjacent rcd⟩,
      ⟨indep hA, indep hB, indep hC, indep hD⟩,
      ⟨rab, rbc, rcd, rda⟩,
      ⟨localM hB, localM hC, localM hD, localM hA⟩⟩

end Sic4.PolePartition
