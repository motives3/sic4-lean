import Sic4.PoleRankFour

/-! Any active principal piece with both localized moments has rank four.
The auxiliary rank lemmas compare its rows on different column sets. -/
noncomputable section
namespace Sic4.PolePartition
open Matrix
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H S : Set ι}

/-- Removing columns after restricting the rows cannot increase rank. -/
theorem restrict_rank (sub : S ⊆ H) :
    (N.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).rank ≤
      (N.submatrix (Subtype.val : H → ι) id).rank := by
  let T := N.submatrix (Subtype.val : H → ι) id
  let e (i : S) : H := ⟨i.val,sub i.property⟩
  have a := Matrix.rank_submatrix_le e (Equiv.refl ι) T
  have b := Matrix.rank_submatrix_le (Subtype.val : S → ι) (Equiv.refl S)
    (T.submatrix e (Equiv.refl ι))ᵀ
  have d : (N.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))ᵀ.rank ≤ T.rank :=
    b.trans ((Matrix.rank_transpose _).le.trans a)
  rwa [Matrix.rank_transpose] at d

/-- If all available row rank survives on a principal block, every
nonzero ambient row stays nonzero there. -/
theorem outgoing_of_saturated (row : ∀ i, ∃ j, N i j ≠ 0)
    (sat : (N.submatrix (Subtype.val : H → ι) id).rank ≤
      (N.submatrix (Subtype.val : H → ι) (Subtype.val : H → ι)).rank) :
    ∀ i ∈ H, ∃ j ∈ H, N i j ≠ 0 := by
  intro i hi
  obtain ⟨j,hj⟩ := row i
  let T := N.submatrix (Subtype.val : H → ι) id
  obtain ⟨a,ha⟩ := FourierPivot.column_lift T (Equiv.refl H) (Subtype.val : H → ι) sat j
  by_contra! h
  apply hj
  change T ⟨i,hi⟩ j = 0
  rw [← ha ⟨i,hi⟩]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (h k.val k.property) _

end Sic4.PolePartition

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale FourierTail PolePartition
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- A local form of the rank obstruction. Other labels need not be
inactive. The moments used here are those of the selected matrix. -/
theorem StrictLeading.principal_four (hs : StrictLeading A ρ)
    (c : Ground V) {S : Set (activeRows A)} (hn : S.Nonempty)
    (row : ∀ i ∈ S, ∃ j ∈ S, coreMatrix A i j ≠ 0)
    (col : ∀ j ∈ S, ∃ i ∈ S, coreMatrix A i j ≠ 0)
    (m : Moments ((coreMatrix A).submatrix (Subtype.val : S → activeRows A)
      (Subtype.val : S → activeRows A)) Set.univ) :
    4 ≤ ((coreMatrix A).submatrix (Subtype.val : S → activeRows A)
      (Subtype.val : S → activeRows A)).rank := by
  letI := c.two
  letI := c.five
  letI : Nonempty S := hn.to_subtype
  let N := (coreMatrix A).submatrix (Subtype.val : S → activeRows A)
    (Subtype.val : S → activeRows A)
  have out (i : S) : ∃ j, N i j ≠ 0 := by
    obtain ⟨j,hj,nz⟩ := row i i.property
    exact ⟨⟨j,hj⟩,nz⟩
  have inc (j : S) : ∃ i, N i j ≠ 0 := by
    obtain ⟨i,hi,nz⟩ := col j j.property
    exact ⟨⟨i,hi⟩,nz⟩
  have ori : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0 :=
    fun _ _ e => hs.oriented e
  change 4 ≤ N.rank
  by_contra! lo
  obtain ⟨U,W,Z,h⟩ := threeBlocks_of_rank ori (show N.rank ≤ 3 by omega) out inc m
  obtain ⟨nu,nw,nz⟩ := h.card_bounds
  obtain ⟨B,hB⟩ := regauge R A.weight A.nz
  let f : S ↪ Label := ⟨fun i => i.val.val, fun _ _ e => Subtype.ext (Subtype.ext e)⟩
  have red (i j : S) :
      Reduces V ((A.scale : K) * B.gram (f i) (f j)) (N i j) := by
    refine ⟨A.entry (f i) (f j), ?_, rfl⟩
    rw [hB]
    change (A.scale : K) * (A.weight (f i) / A.weight (f j)) * R.gram (f i) (f j) = _
    ring
  obtain ⟨P,D,E,pd,de,ep⟩ := PoleClass.extract f red h nu nw nz
  exact no_three c hs.nonzero ⟨A.scale,rfl,hs.vanishes⟩ pd de ep

end Sic4.SIC
