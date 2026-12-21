import Sic4.PoleRestrictions
import Sic4.PoleRowSplit

/-! Removing any family of proportional rows preserves rank four.
The same is true for columns, without any further moment hypotheses. -/
noncomputable section
namespace Sic4.PolePartition
open Matrix
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- The two row ranks alone force both the localized moments and
the sharper principal rank bound needed for the four rectangles. -/
theorem Restrictions.row_stable (h : Restrictions N)
    (shared : (N.submatrix (Subtype.val : ↥(Hᶜ : Set ι) → ι) id).rank ≤ 1) :
    (N.submatrix (Subtype.val : H → ι) id).rank = 4 := by
  apply le_antisymm ((Matrix.rank_submatrix_le _ (Equiv.refl ι) N).trans_eq h.rank)
  by_contra! hlow
  have lo : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3 := Nat.le_of_lt_succ hlow
  obtain ⟨m,n⟩ := row_split_moments h.moments h.rank shared lo
  exact h.exclude (fourBlocks_of_rank h.row h.col h.oriented shared (h.inner m lo) lo h.cycle m n)

theorem Restrictions.col_stable (h : Restrictions N)
    (shared : (N.submatrix id (Subtype.val : ↥(Hᶜ : Set ι) → ι)).rank ≤ 1) :
    (N.submatrix id (Subtype.val : H → ι)).rank = 4 := by
  rw [← Matrix.rank_transpose] at shared ⊢
  exact h.transposed.row_stable (H:=H) shared

/-- A nonzero column cannot vanish on a set spanning the whole row space. -/
private theorem not_full (h : Restrictions N) {j : ι} (hz : ∀ i ∈ H, N i j = 0) :
    (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3 := by
  by_contra! high
  have sat : Nᵀ.rank ≤ (Nᵀ.submatrix (Equiv.refl ι) (Subtype.val : H → ι)).rank := by
    change Nᵀ.rank ≤ (N.submatrix (Subtype.val : H → ι) id)ᵀ.rank
    rw [rank_transpose,rank_transpose,h.rank]
    exact high
  obtain ⟨i,hi⟩ := h.col j
  obtain ⟨a,ha⟩ := FourierPivot.column_lift Nᵀ (Equiv.refl ι) (Subtype.val : H → ι) sat i
  apply hi
  change Nᵀ j i = 0
  rw [← ha j]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hz k.val k.property) _

set_option maxHeartbeats 800000 in
/-- In a nonempty piece carrying both moments, the two ambient factor
spans are either both full or both proper. -/
theorem Restrictions.proper (h : Restrictions N) (hn : H.Nonempty) (m : Moments N H)
    (lo : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3) :
    (N.submatrix id (Subtype.val : H → ι)).rank ≤ 3 := by
  obtain ⟨i,_,e⟩ := h.sink hn m lo
  rw [← rank_transpose]
  change (Nᵀ.submatrix (Subtype.val : H → ι) id).rank ≤ 3
  exact not_full (H:=H) h.transposed (j:=i) (fun j hj => e j hj)

theorem Restrictions.full_iff (h : Restrictions N) (hn : H.Nonempty) (m : Moments N H) :
    (N.submatrix (Subtype.val : H → ι) id).rank = 4 ↔
    (N.submatrix id (Subtype.val : H → ι)).rank = 4 := by
  have ub : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 4 :=
    (Matrix.rank_submatrix_le _ (Equiv.refl ι) N).trans_eq h.rank
  have vb : (N.submatrix id (Subtype.val : H → ι)).rank ≤ 4 := by
    rw [← rank_transpose]
    exact (Matrix.rank_submatrix_le _ (Equiv.refl ι) Nᵀ).trans_eq h.transposed.rank
  constructor
  · intro full
    by_contra ne
    have low : (N.submatrix id (Subtype.val : H → ι)).rank ≤ 3 := by omega
    rw [← rank_transpose] at low full
    have z := h.transposed.proper hn m.transposed low
    exact (by decide : ¬4 ≤ 3) (full.symm.le.trans z)
  · intro full
    by_contra ne
    have low : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3 := by omega
    exact (by decide : ¬4 ≤ 3) (full.symm.le.trans (h.proper hn m low))

end Sic4.PolePartition

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleCycles PolePartition
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- Removing the labels outside H preserves full row rank whenever their
rows have rank at most one. The dual assertion holds independently. -/
theorem StrictLeading.rank_stable (hs : StrictLeading A ρ) (c : ℚ →+* V)
    (H : Set (activeRows A)) :
    (((coreMatrix A).submatrix (Subtype.val : ↥(Hᶜ : Set (activeRows A)) → activeRows A) id).rank ≤ 1 →
      ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank = 4) ∧
    (((coreMatrix A).submatrix id (Subtype.val : ↥(Hᶜ : Set (activeRows A)) → activeRows A)).rank ≤ 1 →
      ((coreMatrix A).submatrix id (Subtype.val : H → activeRows A)).rank = 4) :=
  ⟨(hs.restrictions c).row_stable, (hs.restrictions c).col_stable⟩

end Sic4.SIC
