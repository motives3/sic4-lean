import Sic4.PoleReduction

/-!
Extending a rank-saturating pivot by one or more labels. The row and column
scalings used before reduction are independent and need not be integral.
-/

noncomputable section
namespace Sic4.FourierPivot

open Matrix
open scoped Matrix

section Pivot
variable {F ι κ μ ν : Type*} [Field F] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] [Fintype μ] in
/-- If a submatrix has the rank of the full matrix, its selected columns
span all full columns, with the same coefficients on every row. -/
theorem column_lift (T : Matrix μ ν F) (r : ι → μ) (c : κ → ν)
    (rk : T.rank ≤ (T.submatrix r c).rank) (j : ν) :
    ∃ a : κ → F, ∀ i, (fun t => T i (c t)) ⬝ᵥ a = T i j := by
  let L := T.submatrix id c
  have incl : LinearMap.range L.mulVecLin ≤ LinearMap.range T.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨c k, rfl⟩
  have le : T.rank ≤ L.rank :=
    rk.trans (Matrix.rank_submatrix_le r (Equiv.refl κ) L)
  have he : LinearMap.range L.mulVecLin = LinearMap.range T.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le incl le
  have hj : T.col j ∈ LinearMap.range L.mulVecLin := by
    rw [he, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨a, ha⟩ := hj
  exact ⟨a, fun i => congrFun ha i⟩

/-- A rectangular pivot need not be square or invertible. A chosen external
column and row lift simultaneously, and recover the corner entry. -/
theorem rectangular_pivot (T : Matrix μ ν F) (r : ι → μ) (c : κ → ν)
    (rk : T.rank ≤ (T.submatrix r c).rank) (i : μ) (j : ν) :
    ∃ (a : κ → F) (b : ι → F),
      T.submatrix r c *ᵥ a = (fun t => T (r t) j) ∧
      b ᵥ* T.submatrix r c = (fun t => T i (c t)) ∧
      (fun t => T i (c t)) ⬝ᵥ a = T i j := by
  obtain ⟨a, ha⟩ := column_lift T r c rk j
  have hrt : Tᵀ.rank ≤ (Tᵀ.submatrix c r).rank := by
    change Tᵀ.rank ≤ (T.submatrix r c)ᵀ.rank
    rwa [Matrix.rank_transpose, Matrix.rank_transpose]
  obtain ⟨b, hb⟩ := column_lift Tᵀ c r hrt i
  refine ⟨a, b, funext fun t => ha (r t), ?_, ha i⟩
  rw [← Matrix.mulVec_transpose]
  exact funext fun t => hb (c t)

/-- The four-mode pivot and an extra row and column indexed by `none`. -/
theorem pivot (K : Matrix ι ι F) (T : Matrix (Option ι) (Option ι) F)
    (hK : K.rank = 4) (hT : T.rank ≤ 4) (h : T.submatrix some some = K) :
    ∃ a b : ι → F, K *ᵥ a = (fun i => T (some i) none) ∧
      b ᵥ* K = (fun i => T none (some i)) ∧
      (fun i => T none (some i)) ⬝ᵥ a = T none none := by
  subst K
  exact rectangular_pivot T some some (hT.trans hK.ge) none none

/-- The recovered corner is independent of the chosen preimage of the column. -/
theorem pivot_value (K : Matrix ι ι F) (T : Matrix (Option ι) (Option ι) F)
    (hK : K.rank = 4) (hT : T.rank ≤ 4) (h : T.submatrix some some = K)
    (a : ι → F) (ha : K *ᵥ a = (fun i => T (some i) none)) :
    (fun i => T none (some i)) ⬝ᵥ a = T none none := by
  obtain ⟨x,b,hx,hb,hv⟩ := pivot K T hK hT h
  rw [← hb, ← dotProduct_mulVec, ha, ← hx, dotProduct_mulVec, hb, hv]

end Pivot


section Residue
variable {L α β : Type*} [Field L]

/-- Entrywise reduction of an integral rectangular matrix cannot increase rank. -/
theorem residue_rank_le [Fintype α] [Fintype β]
    (V : ValuationSubring L) (B : Matrix α β V) :
    (B.map (IsLocalRing.residue V)).rank ≤ (B.map V.toSubring.subtype).rank := by
  let f : V →+* L := V.toSubring.subtype
  let A := B.map f
  apply PoleReduction.Gauge.rank_le_of_minors
  intro γ _ _ r c hn
  have h₁ := Matrix.rank_submatrix_le r (Equiv.refl β) A
  have h₂ := Matrix.rank_submatrix_le c (Equiv.refl γ) (A.submatrix r (Equiv.refl β))ᵀ
  rw [Matrix.rank_transpose] at h₂
  have h₃ : (A.submatrix r c)ᵀ.rank ≤ A.rank := h₂.trans h₁
  rw [Matrix.rank_transpose] at h₃
  have zero : (B.submatrix r c).det = 0 := by
    apply (show Function.Injective f from fun _ _ h => Subtype.ext h)
    rw [RingHom.map_det, map_zero]
    change (A.submatrix r c).det = 0
    by_contra he
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
    rw [Matrix.rank_of_isUnit _ hu] at h₃
    exact hn.not_ge h₃
  change ((IsLocalRing.residue V).mapMatrix (B.submatrix r c)).det = 0
  rw [← RingHom.map_det, zero, map_zero]

/-- Rows and columns may be selected and scaled separately, even with repeated labels. -/
def scaledRect (V : ValuationSubring L) (R : Reciprocal L (1/5))
    (u : α → Label) (v : β → Label) (s : α → L) (t : β → L)
    (bounded : ∀ i j, s i * R.gram (u i) (v j) * t j ∈ V) :
    Matrix α β (IsLocalRing.ResidueField V) :=
  Matrix.of fun i j => IsLocalRing.residue V ⟨_, bounded i j⟩

theorem scaledRectRank [Fintype α] [Fintype β] (V : ValuationSubring L)
    (R : Reciprocal L (1/5)) (u : α → Label) (v : β → Label) (s : α → L) (t : β → L)
    (bounded : ∀ i j, s i * R.gram (u i) (v j) * t j ∈ V) :
    (scaledRect V R u v s t bounded).rank ≤ 4 := by
  let B : Matrix α β V := Matrix.of fun i j => ⟨_, bounded i j⟩
  let X : Matrix α (Fin 4) L := Matrix.of fun i k => s i * R.v (u i) k
  let Y : Matrix (Fin 4) β L := Matrix.of fun k j => R.u (v j) k * t j
  have fac : B.map V.toSubring.subtype = X * Y := by
    ext i j
    change s i * R.gram (u i) (v j) * t j = _
    simp only [X, Y, Matrix.mul_apply, Matrix.of_apply, Reciprocal.gram, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply (residue_rank_le V B).trans
  rw [fac]
  exact (Matrix.rank_mul_le_left X Y).trans (X.rank_le_card_width.trans_eq (Fintype.card_fin _))

/-- The square restriction used for adjoining one external label. -/
def scaledResidue (V : ValuationSubring L) (R : Reciprocal L (1/5))
    (u : α → Label) (s t : α → L)
    (bounded : ∀ i j, s i * R.gram (u i) (u j) * t j ∈ V) :
    Matrix α α (IsLocalRing.ResidueField V) :=
  scaledRect V R u u s t bounded

theorem scaledResidueRank [Fintype α] (V : ValuationSubring L) (R : Reciprocal L (1/5))
    (u : α → Label) (s t : α → L)
    (bounded : ∀ i j, s i * R.gram (u i) (u j) * t j ∈ V) :
    (scaledResidue V R u s t bounded).rank ≤ 4 :=
  scaledRectRank V R u u s t bounded

/-- Direct application of the rank-four pivot to a bounded list. -/
theorem scaledResiduePivot [Fintype α] (V : ValuationSubring L) (R : Reciprocal L (1/5))
    (u : Option α → Label) (s t : Option α → L)
    (bounded : ∀ i j, s i * R.gram (u i) (u j) * t j ∈ V)
    (K : Matrix α α (IsLocalRing.ResidueField V)) (hK : K.rank = 4)
    (h : (scaledResidue V R u s t bounded).submatrix some some = K) :
    let T := scaledResidue V R u s t bounded
    ∃ a b : α → IsLocalRing.ResidueField V,
      K *ᵥ a = (fun i => T (some i) none) ∧
      b ᵥ* K = (fun i => T none (some i)) ∧
      (fun i => T none (some i)) ⬝ᵥ a = T none none :=
  pivot K _ hK (scaledResidueRank V R u s t bounded) h

end Residue

end Sic4.FourierPivot
