import Sic4.PoleStability

/-! A cover carrying both moments cannot consist entirely of classes
sharing a row or column factor. The classes may overlap and their number
is arbitrary. Shared factors orient the edges between classes, and the
rank bound controls the possibly incomplete rectangles on a quadrangle. -/

namespace Sic4.PolePartition

open Matrix
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {P : Finset (Set ι)}
  {A B C D : Set ι}

namespace SharedCover

private def SameOut (N : Matrix ι ι F) (A : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ A → ∀ ⦃j⦄, j ∈ A → ∀ ⦃x⦄, N i x ≠ 0 → N j x ≠ 0

private def Shared (N : Matrix ι ι F) (A : Set ι) : Prop :=
  SameOut N A ∨ SameOut Nᵀ A

private theorem same_out (h : Restrictions N)
    (rk : (N.submatrix (Subtype.val : A → ι) id).rank ≤ 1) : SameOut N A := by
  intro i hi j hj x e
  obtain ⟨y, hy⟩ := h.row j
  have hm := rowRankLE_of_rank rk ![i,j] ![x,y]
    (by intro a; fin_cases a <;> first | exact hi | exact hj)
    (fun _ => Set.mem_univ _) (by simp)
  rw [det_fin_two] at hm
  have eq : N i x * N j y = N i y * N j x := sub_eq_zero.mp hm
  exact right_ne_zero_of_mul (eq.symm.trans_ne (mul_ne_zero e hy))

/-- Opposite arcs between two classes can be moved to a common pair of endpoints. -/
private theorem reverse (h : Restrictions N) (sA : Shared N A) (sB : Shared N B)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ B) (e : N a b ≠ 0)
    {y x : ι} (hy : y ∈ B) (hx : x ∈ A) : N y x = 0 := by
  by_contra f
  obtain ⟨z, zb, yz⟩ : ∃ z, N z b ≠ 0 ∧ N y z ≠ 0 := by
    rcases sA with out | inc
    · exact ⟨x, out ha hx e, f⟩
    · exact ⟨a, e, inc hx ha f⟩
  rcases sB with out | inc
  · exact out hy hb yz (h.oriented zb)
  · exact inc hb hy zb (h.oriented yz)

private theorem independent (h : Restrictions N) (sA : Shared N A) : Independent N A := by
  intro i hi j hj
  by_contra e
  exact e (reverse h sA sA hi hj e hi hj)

/-- A zero upper right block reduces the five-row minor to a product. -/
private theorem two_three (h : Restrictions N) (r p : Fin 2 → ι) (s q : Fin 3 → ι)
    (hz : ∀ i j, N (r i) (q j) = 0) :
    (N.submatrix r p).det * (N.submatrix s q).det = 0 := by
  have small : RankLE N Set.univ Set.univ 4 := by
    apply rowRankLE_of_rank
    exact (Matrix.rank_submatrix_le _ (Equiv.refl ι) N).trans_eq h.rank
  have hm := small (Sum.elim r s) (Sum.elim p q)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) (by simp)
  have split : N.submatrix (Sum.elim r s) (Sum.elim p q) =
      fromBlocks (N.submatrix r p) 0 (N.submatrix s p) (N.submatrix s q) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact hz i j
    | inr i => cases j <;> rfl
  rwa [split, det_fromBlocks_zero₁₂] at hm

/-- The diagonal from C to A determines how to group the five rows.
In either order the other three cycle entries multiply the chosen minor. -/
private theorem cycle_flat (h : Restrictions N)
    (sA : Shared N A) (sB : Shared N B) (sC : Shared N C) (sD : Shared N D)
    {a b c d : ι} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D)
    (ab : N a b ≠ 0) (bc : N b c ≠ 0) (cd : N c d ≠ 0) (da : N d a ≠ 0) :
    Flat N A B := by
  intro u hu v hv x hx y hy
  have ua := independent h sA hu ha
  have va := independent h sA hv ha
  have cc := independent h sC hc hc
  by_cases ca : N c a = 0
  · have zero := two_three h ![b,c] ![c,d] ![u,v,d] ![x,y,a] (by
      intro i j
      fin_cases i <;> fin_cases j
      · exact independent h sB hb hx
      · exact independent h sB hb hy
      · exact h.oriented ab
      · exact reverse h sB sC hb hc bc hc hx
      · exact reverse h sB sC hb hc bc hc hy
      · exact ca)
    rw [det_fin_two, det_fin_three] at zero
    simp [cc, ua, va, bc, cd] at zero
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ da
    rw [sub_mul, zero_mul]
    exact zero
  · have zero := two_three h ![u,v] ![x,y] ![b,c,d] ![c,d,a] (by
      intro i j
      fin_cases i <;> fin_cases j
      · exact reverse h sC sA hc ha ca hu hc
      · exact reverse h sD sA hd ha da hu hd
      · exact ua
      · exact reverse h sC sA hc ha ca hv hc
      · exact reverse h sD sA hd ha da hv hd
      · exact va)
    rw [det_fin_two, det_fin_three] at zero
    simp [cc, independent h sD hd hd, h.oriented cd, bc, cd, da] at zero
    exact sub_eq_zero.mp zero

/-- Retain labels incident to both consecutive rectangles. -/
private def Trim (N : Matrix ι ι F) (A B C : Set ι) : Set ι :=
  {j ∈ B | (∃ i ∈ A, N i j ≠ 0) ∧ (∃ k ∈ C, N j k ≠ 0)}

omit [Fintype ι] in
private theorem trim_rect (f : Flat N B C) :
    Rectangle N (Trim N A B C) (Trim N B C D) := by
  refine ⟨fun _ hi _ hj _ hx _ hy => f hi.1 hj.1 hx.1 hy.1, ?_⟩
  intro i hi j hj
  obtain ⟨y, hy, iy⟩ := hi.2.2
  obtain ⟨x, hx, xj⟩ := hj.2.1
  exact left_ne_zero_of_mul ((f hi.1 hx hj.1 hy).trans_ne (mul_ne_zero iy xj))

private theorem trim_moments (m : Moments N B) :
    LocalMoments N (Trim N D A B) (Trim N A B C) (Trim N B C D) := by
  have loc : Localizes N B (Trim N D A B) (Trim N A B C) (Trim N B C D) :=
    ⟨fun _ hj => hj.1, fun i hi k hk j hj ij jk => ⟨hj, ⟨i, hi.1, ij⟩, k, hk.1, jk⟩⟩
  exact loc.transfer m

private theorem trim_independent (h : Restrictions N) (sB : Shared N B) :
    Independent N (Trim N A B C) :=
  fun _ hi _ hj => independent h sB hi.1 hj.1

private theorem adjacent (h : Restrictions N) (ab : Rectangle N A B) : Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  have loop := ab.2 hi hj
  exact loop (h.oriented loop)

private theorem opposite (h : Restrictions N) {b : ι} (hb : b ∈ B)
    (ab : Rectangle N A B) (bc : Rectangle N B C) : Disjoint A C := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact bc.2 hb hj (h.oriented (ab.2 hi hb))

end SharedCover

open SharedCover

/-- The four classes through a quadrangle suffice, regardless of the total
number of classes or of overlap in the original cover. -/
theorem Restrictions.no_shared (h : Restrictions N) (cover : ∀ i, ∃ H ∈ P, i ∈ H)
    (each : ∀ H ∈ P, Moments N H ∧
      ((N.submatrix (Subtype.val : H → ι) id).rank ≤ 1 ∨
       (N.submatrix id (Subtype.val : H → ι)).rank ≤ 1)) : False := by
  have shared {H} (hH : H ∈ P) : Shared N H := by
    rcases (each H hH).2 with lo | lo
    · exact .inl (same_out h lo)
    · rw [← rank_transpose] at lo
      exact .inr (same_out h.transposed lo)
  obtain ⟨a, b, c, d, ab, bc, cd, da⟩ := h.cycle
  obtain ⟨A, hA, ha⟩ := cover a
  obtain ⟨B, hB, hb⟩ := cover b
  obtain ⟨C, hC, hc⟩ := cover c
  obtain ⟨D, hD, hd⟩ := cover d
  have ua : a ∈ Trim N D A B := ⟨ha, ⟨d, hd, da⟩, b, hb, ab⟩
  have ub : b ∈ Trim N A B C := ⟨hb, ⟨a, ha, ab⟩, c, hc, bc⟩
  have uc : c ∈ Trim N B C D := ⟨hc, ⟨b, hb, bc⟩, d, hd, cd⟩
  have ud : d ∈ Trim N C D A := ⟨hd, ⟨c, hc, cd⟩, a, ha, da⟩
  have sA := shared hA
  have sB := shared hB
  have sC := shared hC
  have sD := shared hD
  have rab : Rectangle N (Trim N D A B) (Trim N A B C) :=
    trim_rect (cycle_flat h sA sB sC sD ha hb hc hd ab bc cd da)
  have rbc : Rectangle N (Trim N A B C) (Trim N B C D) :=
    trim_rect (cycle_flat h sB sC sD sA hb hc hd ha bc cd da ab)
  have rcd : Rectangle N (Trim N B C D) (Trim N C D A) :=
    trim_rect (cycle_flat h sC sD sA sB hc hd ha hb cd da ab bc)
  have rda : Rectangle N (Trim N C D A) (Trim N D A B) :=
    trim_rect (cycle_flat h sD sA sB sC hd ha hb hc da ab bc cd)
  exact h.exclude (U := Trim N D A B) (W := Trim N A B C) (Z := Trim N B C D) (T := Trim N C D A)
    ⟨⟨⟨a, ua⟩, ⟨b, ub⟩, ⟨c, uc⟩, ⟨d, ud⟩⟩,
      ⟨adjacent h rab, opposite h ub rab rbc, (adjacent h rda).symm,
        adjacent h rbc, opposite h uc rbc rcd, adjacent h rcd⟩,
      ⟨trim_independent h sA, trim_independent h sB, trim_independent h sC, trim_independent h sD⟩,
      ⟨rab, rbc, rcd, rda⟩,
      ⟨trim_moments (each B hB).1, trim_moments (each C hC).1,
        trim_moments (each D hD).1, trim_moments (each A hA).1⟩⟩

end Sic4.PolePartition
