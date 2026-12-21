import Sic4.TernaryExtension
import Sic4.DyadOddExclusion

/-! Integrality at three for the entire reciprocal chart.
The residue degree, the ramification and the value group are unrestricted. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale FourierTail Matrix

variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- The same combinatorial obstruction applies in both residue characteristics.
In characteristic three it permits a six-label part of dyad rank three. -/
theorem StrictLeading.exclude (hs : StrictLeading A ρ) (c : Ground V) : False := by
  letI := c.two
  letI := c.five
  apply DyadSplit.odd_exclusion (hs.restrictions c) (hs.core_triangle c)
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 16)

/-- A pole in a normalized row chart would admit a strict leading witness. -/
theorem integral_of_roots (c : Ground V) (roots : HasRoots K) (R : Reciprocal K (1/5))
    {a : Label} (ha : ∀ i, R.gram a i = 1) (i j : Label) : R.gram i j ∈ V := by
  by_contra he
  obtain ⟨B,r,hs,hw,ht,hp,hb,hc,hd,hy⟩ := critical_matrix V c roots R ha he
  obtain ⟨hm,hq⟩ := B.reduced_moments c ht
  have witness : StrictLeading B r :=
    ⟨hs,hw,ht,hp,hb,hc,hd,hy,fun h => B.oriented c ht h,B.leading_rank_le,hm,hq⟩
  exact witness.exclude c

/-- All entries are integral at every place of residue characteristic three. -/
theorem integral_three (V : ValuationSubring K) [CharP (ResidueField V) 3]
    (R : Reciprocal K (1/5)) {a : Label} (ha : ∀ i, R.gram a i = 1) :
    ∀ i j, R.gram i j ∈ V := by
  apply noPoleThree_of_closed _ V R ha
  intro L hL hcl W hw T ht
  exact integral_of_roots ⟨.inr hw⟩
    (fun _ hn x => IsAlgClosed.exists_pow_nat_eq x hn) T ht

/-- Reduction in the same gauge preserves all labels, the reciprocal
products and the rank. Every entry has nonzero residue. -/
theorem specialize_three (V : ValuationSubring K) [CharP (ResidueField V) 3]
    (R : Reciprocal K (1/5)) {a : Label} (ha : ∀ i, R.gram a i = 1) :
    ∃ T : Reciprocal (ResidueField V) (1/5), T.gramMatrix.rank = 4 ∧
      (∀ j, T.gram a j = 1) ∧ ∀ i j, Reduces V (R.gram i j) (T.gram i j) ∧
        T.gram i j ≠ 0 := by
  obtain ⟨T,red⟩ := reduce_three V R (integral_three V R ha)
  refine ⟨T,T.gram_rank,fun j => ?_,fun i j => ⟨red i j,T.gram_ne i j⟩⟩
  exact (red a j).unique (by rw [ha]; exact ⟨1,rfl,map_one _⟩)

/-- Both an entry and its inverse lie in the same valuation ring. -/
theorem units_three (V : ValuationSubring K) [CharP (ResidueField V) 3]
    (R : Reciprocal K (1/5)) {a : Label} (ha : ∀ i, R.gram a i = 1)
    (i j : Label) : R.gram i j ∈ V ∧ (R.gram i j)⁻¹ ∈ V := by
  obtain ⟨_,_,_,red⟩ := specialize_three V R ha
  exact ⟨(red i j).1.mem,((red i j).1.inv (red i j).2).mem⟩

theorem chart_specialization_three (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    {a : Label} {G : Matrix Label Label ℂ} (hg : G ∈ shapeChart a) :
    ∃ T : Reciprocal (ResidueField V) (1/5), T.gramMatrix.rank = 4 ∧
      (∀ j, T.gram a j = 1) ∧ ∀ i j, Reduces V (G i j) (T.gram i j) ∧
        T.gram i j ≠ 0 := by
  obtain ⟨B,rfl⟩ := Reciprocal.of_gram_rank_le G hg.1 hg.2.1 hg.2.2.1 (by norm_num)
  exact specialize_three V B hg.2.2.2

theorem triple_units_three (S : SIC) (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    (a i j : Label) : S.triple a i j ∈ V ∧ (S.triple a i j)⁻¹ ∈ V := by
  obtain ⟨T,_,_,red⟩ := chart_specialization_three V (S.chartGram_mem a)
  have link : S.chartGram a j a = if a=j then 1 else 1/5 := by
    have d := (S.chartGram_mem a).2
    split
    · subst j; exact d.1 _
    · rename_i h
      simpa only [d.2.2,one_mul] using d.2.1 _ _ h
  have t := (red i j).1.mul (red j a).1
  have n := mul_ne_zero (red i j).2 (red j a).2
  rw [S.chart_triple a i j,← link]
  exact ⟨t.mem,(t.inv n).mem⟩

end Sic4.SIC
