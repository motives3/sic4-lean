import Sic4.DyadicAdjacent
import Sic4.PoleTwoDyads

/-! The marked array and its minors of orders three and four. -/

namespace Sic4.Dyadic

open Matrix

/-- Deleting the marked direction drops the rank by at least one.
The marked row and column are retained as zero vectors. -/
theorem marked_array_rank {K : Type} [Field K]
    (T : Matrix (Fin 16) (Fin 16) K) (hr : T.rank ≤ 4) (a : Fin 16)
    (q : K) (nq : q ≠ 0) (aa : T a a = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1) :
    (Matrix.of fun i j => if i = a ∨ j = a then 0 else edge T q i a j - 1).rank ≤ 3 := by
  let U := LinearMap.range T.mulVecLin
  let ev : (Fin 16 → K) →ₗ[K] K := LinearMap.proj a
  let W := U ⊓ LinearMap.ker ev
  have col (u : Fin 16) : T.col u ∈ U := by
    unfold U
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨u, rfl⟩
  have strict : W < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have hz : T a a = 0 := LinearMap.mem_ker.mp (h (col a)).2
    exact nq (aa.symm.trans hz)
  have bound : Module.finrank K W ≤ 3 :=
    Nat.le_of_lt_succ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt strict) hr)
  let L : (Fin 16 → K) →ₗ[K] (Fin 16 → K) := LinearMap.pi fun i =>
    (if i = a then 0 else T a i) • (LinearMap.proj i : (Fin 16 → K) →ₗ[K] K)
  let A := Matrix.of fun i j => if i = a ∨ j = a then 0 else edge T q i a j - 1
  have image : LinearMap.range A.mulVecLin ≤ W.map L := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases ja : j = a
    · subst j
      refine ⟨0, W.zero_mem, ?_⟩
      rw [map_zero]
      ext i
      simp [A]
    refine ⟨(q * T j a) • T.col j - T.col a,
      ⟨U.sub_mem (U.smul_mem _ (col j)) (col a), ?_⟩, ?_⟩
    · apply LinearMap.mem_ker.mpr
      change q * T j a * T a j - T a a = 0
      rw [mul_assoc, opp j a ja, mul_one, aa, sub_self]
    · ext i
      change (if i = a then 0 else T a i) * (q * T j a * T i j - T i a) =
        if i = a ∨ j = a then 0 else edge T q i a j - 1
      by_cases ia : i = a
      · rw [if_pos ia, zero_mul, if_pos (Or.inl ia)]
      rw [if_neg ia, if_neg (not_or.mpr ⟨ia, ja⟩)]
      unfold edge
      linear_combination -opp i a ia
  exact (Submodule.finrank_mono image).trans ((Submodule.finrank_map_le L W).trans bound)

/-- With two fixed row and column labels, the bordered three-minors
factor into a function of the last row times a function of the last column. -/
theorem pole_minor {K : Type} [Field K] (H : Matrix (Fin 16) (Fin 16) K)
    (rank : H.rank ≤ 3) (r s i x j y : Fin 16) :
    let D := fun v w => (!![H r r, H r s, H r w;
                            H s r, H s s, H s w;
                            H v r, H v s, H v w]).det
    D i j * D x y = D i y * D x j := by
  obtain ⟨U, V, fac⟩ := PoleTwoDyads.rank_factor rank
  let pick (t : Fin 16) := ![r, s, t]
  have block (v w : Fin 16) :
      !![H r r, H r s, H r w;
         H s r, H s s, H s w;
         H v r, H v s, H v w] = U.submatrix (pick v) id * V.submatrix id (pick w) := by
    rw [fac]
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  dsimp only
  rw [block i j, block x y, block i y, block x j]
  simp only [Matrix.det_mul]
  ring

/-- Every four-minor vanishes, with no distinctness conditions on the labels. -/
theorem four_minor {K : Type} [Field K] (H : Matrix (Fin 16) (Fin 16) K)
    (rank : H.rank ≤ 3) (i j k l a b c d : Fin 16) :
    (!![H i a, H i b, H i c, H i d;
        H j a, H j b, H j c, H j d;
        H k a, H k b, H k c, H k d;
        H l a, H l b, H l c, H l d]).det = 0 := by
  obtain ⟨U, V, fac⟩ := PoleTwoDyads.rank_factor rank
  let X := U.submatrix ![i, j, k, l] id
  let Y := V.submatrix id ![a, b, c, d]
  have block :
      !![H i a, H i b, H i c, H i d;
         H j a, H j b, H j c, H j d;
         H k a, H k b, H k c, H k d;
         H l a, H l b, H l c, H l d] = X * Y := by
    rw [fac]
    ext u v
    fin_cases u <;> fin_cases v <;> rfl
  rw [block]
  by_contra ne
  have full := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
  have bound : (X * Y).rank ≤ 3 := (Matrix.rank_mul_le_left X Y).trans X.rank_le_width
  rw [Matrix.rank_of_isUnit _ full, Fintype.card_fin] at bound
  exact (by decide : ¬4 ≤ (3 : ℕ)) bound

end Sic4.Dyadic
