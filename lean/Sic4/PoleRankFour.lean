import Sic4.PoleRescaledCut
import Sic4.PoleAdjacent
import Sic4.PoleExtract

/-! No pole can have leading rank three. The original Gram is retained
through the rectangular cut and the Fourier endpoint argument. -/
noncomputable section

namespace Sic4.PoleClass
open FourierTail IsLocalRing
variable {K I J L : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J] [Fintype L]
    {A : Part R V δ I} {B : Part R V δ J} {C : Part R V δ L}

/-- Every pair contains a good class, but no pair can have two.
This excludes any three such classes inside the same reciprocal array. -/
theorem no_three (g : PoleReduction.Ground V) (nd : δ ≠ 0) (hd : Reduces V δ 0)
    (ab : Connect A B) (bc : Connect B C) (ca : Connect C A) : False := by
  letI := g.two
  letI := g.five
  rcases ab.one_good bc ca nd hd with ha|hb
  · rcases bc.one_good ca ab nd hd with hb|hc
    · exact ab.not_both g nd ha hb
    · exact ca.not_both g nd hc ha
  · rcases ca.one_good ab bc nd hd with hc|ha
    · exact bc.not_both g nd hb hc
    · exact ab.not_both g nd ha hb

end Sic4.PoleClass

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleMoments Matrix

variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- The rank-three branch of the active matrix is impossible.
No discreteness or a choice of uniformizer is needed. -/
theorem StrictLeading.core_rank_four (hs : StrictLeading A ρ)
    (c : Ground V) : (coreMatrix A).rank = 4 := by
  letI := c.two
  letI := c.five
  apply le_antisymm (hs.active_core c).2.2.2.2.2.2.2
  by_contra ht
  obtain ⟨B,δ,nd,hd,I,J,L,hI,hJ,hL,X,Y,Z,xy,yz,zx⟩ :=
    hs.extract_parts c (by omega)
  exact no_three c nd hd xy yz zx

/-- The unreduced index set has the same rank as the active core. -/
theorem StrictLeading.rank_four (hs : StrictLeading A ρ)
    (c : Ground V) : A.leading.rank = 4 := by
  let r := (Subtype.val : activeRows A → Label)
  have h₁ := Matrix.rank_submatrix_le r (Equiv.refl Label) A.leading
  have h₂ := Matrix.rank_submatrix_le r (Equiv.refl (activeRows A))
    (A.leading.submatrix r (Equiv.refl Label))ᵀ
  rw [Matrix.rank_transpose] at h₂
  have h₃ : (coreMatrix A)ᵀ.rank ≤ A.leading.rank := h₂.trans h₁
  rw [Matrix.rank_transpose,hs.core_rank_four c] at h₃
  exact le_antisymm hs.rank h₃

/-- The four-dimensional dyad system of the active leading matrix has
two vanishing moments and span dimension at most seven. -/
theorem StrictLeading.active_dyads (hs : StrictLeading A ρ) (c : ℚ →+* V) :
    ∃ (X : Matrix (activeRows A) (Fin 4) (ResidueField V))
      (Y : Matrix (Fin 4) (activeRows A) (ResidueField V)),
      X * Y = coreMatrix A ∧ Vanishing (ResidueField V) (dyad X Y) ∧
      Module.finrank (ResidueField V) (Submodule.span (ResidueField V)
        (Set.range (dyad X Y))) ≤ 7 := by
  letI := Gauge.residue_charZero c
  obtain ⟨hne,_,_,_,hz,hp,_,hr⟩ := hs.active_core c
  obtain ⟨X,Y,H⟩ := PoleTwoDyads.rank_factor hr
  have hd := dyad_moments H.symm ((hs.core_rank_four c).trans (Fintype.card_fin 4).symm) hz hp
  have lo : 0 < Fintype.card (activeRows A) := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hne
  have up : Fintype.card (activeRows A) ≤ 16 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 16)
  have hb := size_bound hd (Nat.cast_ne_zero.mpr lo.ne')
  exact ⟨X,Y,H.symm,hd,by omega⟩

/-- The direct implication from infinitely many unrestricted complex
points keeps the original system, the valuation, and both rank equalities. -/
theorem rank_four_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : Gauge R V) (ρ : LogGroup V),
      (∀ i, R.gram a i = 1) ∧ StrictLeading A ρ ∧
      A.leading.rank = 4 ∧ (coreMatrix A).rank = 4 := by
  obtain ⟨F,hF,hcl,W,c,B,T,d,hb,hs⟩ := critical_of_infinite hi
  exact ⟨F,hF,hcl,W,c,B,T,d,hb,hs,hs.rank_four c,hs.core_rank_four c⟩

end Sic4.SIC
