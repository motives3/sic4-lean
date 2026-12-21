import Sic4.DyadDecomposition
import Sic4.DyadBridge
import Sic4.DyadTotals
import Sic4.PolePiece

/-! Applying the matrix splitting theorem on the actual active labels.
All ranks used below are dimensions of subspaces in the same ambient space. -/
noncomputable section

namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F}

def Splits (N : Matrix ι ι F) : Prop :=
  ∃ A B : Set ι, A ∪ B = Set.univ ∧ A.Nonempty ∧ B.Nonempty ∧
    Disjoint (space N A) (space N B)

def MixedPlane (N : Matrix ι ι F) (H : Set ι) : Prop :=
  H.Nonempty ∧ (Hᶜ : Set ι).Nonempty ∧ Disjoint (space N H) (space N Hᶜ) ∧
  Moments N H ∧ finrank F (rows N H) = 2 ∧ finrank F (cols N H) = 2 ∧
  finrank F (space N H) = 3

structure Piece (N : Matrix ι ι F) (H : Set ι) : Prop where
  inside : H.Nonempty
  outside : (Hᶜ : Set ι).Nonempty
  sep : Disjoint (space N H) (space N Hᶜ)
  factor : Bound N H 1
  moments : Moments N H
  size : 2 * finrank F (space N H) + 1 ≤ H.toFinset.card
  row : finrank F (rows N H) ≤ 3
  col : finrank F (cols N H) ≤ 3
  inner : (N.submatrix (Subtype.val : H → ι) (Subtype.val : H → ι)).rank ≤ 2
  otherRow : 2 ≤ finrank F (rows N Hᶜ)
  otherCol : 2 ≤ finrank F (cols N Hᶜ)

/-- If no split is available, the factor bound on the whole set is sharp
as soon as the dyad span has dimension at most seven. -/
theorem connected_lower (h : Restrictions N) (ns : ¬ Splits N) :
    7 ≤ finrank F (space N Set.univ) := by
  have b : Bound N Set.univ 1 := by
    by_contra hb
    obtain ⟨U,W,e,u,w,d⟩ := split_of_excess h.row h.col hb
    exact ns ⟨U,W,e.symm,u,w,d⟩
  have hr : finrank F (rows N Set.univ) = 4 := by
    rw [rows,Set.image_univ,← rank_eq_finrank_span_row,h.rank]
  have hc : finrank F (cols N Set.univ) = 4 := by
    rw [cols,Set.image_univ,← rank_eq_finrank_span_cols,h.rank]
  unfold Bound at b
  omega

end Sic4.DyadSplit

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleMoments PolePartition Matrix DyadSplit Module
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

theorem StrictLeading.piece (hs : StrictLeading A ρ) (c : ℚ →+* V)
    {H : Set (activeRows A)} (hn : H.Nonempty) (outside : (Hᶜ : Set (activeRows A)).Nonempty)
    (sep : Disjoint (space (coreMatrix A) H) (space (coreMatrix A) Hᶜ))
    (factor : Bound (coreMatrix A) H 1) : Piece (coreMatrix A) H := by
  letI := Gauge.residue_charZero c
  obtain ⟨X,Y,fac,m,_⟩ := hs.active_dyads c
  have hr := (hs.core_rank_four c).trans (Fintype.card_fin 4).symm
  have ds := sandwich_sep fac hr sep
  have b := factor
  unfold Bound at b
  rw [rows_rank,cols_rank,sandwich_dim fac hr] at b
  obtain ⟨hm,hx,hy,hz,hx',hy'⟩ := hs.piece_bounds c hn outside fac ds b
  refine ⟨hn,outside,sep,factor,hm,?_,?_,?_,hz,?_,?_⟩
  · have size := component_size m (show H.toFinset.Nonempty by simpa using hn) (by simpa using ds)
    rw [Set.coe_toFinset] at size
    rw [sandwich_dim fac hr]
    exact size
  · rw [rows_rank]; exact hx
  · rw [cols_rank]; exact hy
  · rw [rows_rank]; exact hx'
  · rw [cols_rank]; exact hy'

/-- The other branch, with no possible division of the label set. -/
theorem StrictLeading.connected_seven (hs : StrictLeading A ρ) (c : ℚ →+* V)
    (ns : ¬ Splits (coreMatrix A)) :
    finrank (ResidueField V) (space (coreMatrix A) Set.univ) = 7 ∧
    15 ≤ Fintype.card (activeRows A) := by
  letI := Gauge.residue_charZero c
  obtain ⟨X,Y,fac,m,up⟩ := hs.active_dyads c
  have hr := (hs.core_rank_four c).trans (Fintype.card_fin 4).symm
  have low := connected_lower (hs.restrictions c) ns
  have eq := sandwich_dim fac hr Set.univ
  rw [Set.image_univ] at eq
  have pos : 0 < Fintype.card (activeRows A) := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr (hs.active_core c).1
  have size := size_bound m (Nat.cast_ne_zero.mpr pos.ne')
  omega

end Sic4.SIC
