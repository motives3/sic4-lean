import Sic4.PoleExtension
import Sic4.PoleScale
import Sic4.PoleMoments
import Sic4.ChartGauge

/-! The exact remaining obstruction. A witness retains the original
characteristic-zero Gram as well as its critical residue. -/
noncomputable section
namespace Sic4.SIC
open PoleReduction PoleCycles PoleScale

structure StrictLeading {K : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} (A : Gauge R V) (ρ : LogGroup V) : Prop where
  nonzero : (A.scale : K) ≠ 0
  scale_weight : weight V (A.scale : K) = -ρ
  vanishes : IsLocalRing.residue V A.scale = 0
  positive : 0 < ρ
  bounded : Bounded (fun i j => weight V (R.gram i j) - ρ)
  support : ∀ i j, A.leading i j ≠ 0 ↔
    Critical (fun x y => weight V (R.gram x y) - ρ) i j
  active : ∀ i, (∃ j, A.leading i j ≠ 0) ↔ ∃ k, A.leading k i ≠ 0
  cycle : Triangle A.leading ∨ (¬ Triangle A.leading ∧ Quadrangle A.leading)
  oriented : ∀ {i j}, A.leading i j ≠ 0 → A.leading j i = 0
  rank : A.leading.rank ≤ 4
  square : A.leading * A.leading = 0
  polarized : ∀ a b c d, ∑ i, (A.leading a i * A.leading i b) *
    (A.leading c i * A.leading i d) = 0

def CriticalShape (a : Label) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
    (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : Gauge R V) (ρ : LogGroup V),
    (∀ i, R.gram a i = 1) ∧ StrictLeading A ρ

/-- The nonzero support prevents an integral normalized matrix from
producing a witness. Conversely, an actual pole produces such a witness. -/
theorem noPole_iff_no_critical (a : Label) : NoShapePole a ↔ ¬ CriticalShape a := by
  constructor
  · rintro h ⟨K,hK,_,V,c,R,A,ρ,ha,hs⟩
    obtain ⟨i,j,hij⟩ : ∃ i j, A.leading i j ≠ 0 := by
      rcases hs.cycle with ⟨i,j,_,e,_⟩|⟨_,i,j,_,_,e,_⟩ <;> exact ⟨i,j,e⟩
    have neg (x y) : weight V (R.gram x y) - ρ < 0 :=
      sub_neg.mpr (((weight_le V (R.gram_ne x y)).mpr (h K V c R ha x y)).trans_lt hs.positive)
    obtain ⟨z,hz,he⟩ := (hs.support i j).mp hij
    have aux (x y) : (0 : LogGroup V) + (weight V (R.gram x y) - ρ) ≤ 0 := by
      rw [zero_add]
      exact (neg x y).le
    have le : z ≤ 0 := by simpa only [zero_add] using hz.le (p := fun _ => 0) aux
    exact (ne_of_lt ((add_le_of_nonpos_right le).trans_lt (neg i j))) he
  · intro hn
    apply noPole_of_closed
    intro K hK hclosed V c R ha i j
    by_contra he
    have roots : HasRoots K := fun _ hn x => IsAlgClosed.exists_pow_nat_eq x hn
    obtain ⟨A,ρ,hs,hw,ht,hp,hb,hc,hd,hy⟩ := critical_matrix V c roots R ha he
    obtain ⟨hm,hq⟩ := A.reduced_moments c ht
    exact hn ⟨K,hK,hclosed,V,c,R,A,ρ,ha,
      ⟨hs,hw,ht,hp,hb,hc,hd,hy,fun h => A.oriented c ht h,A.leading_rank_le,hm,hq⟩⟩

theorem critical_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    CriticalShape a := by
  by_contra hn
  exact hi (finite_chart_of_no_pole ((noPole_iff_no_critical a).mpr hn))

/-- The remaining hypothesis is the exclusion of every strict leading
witness, including non-Hermitian ones. -/
theorem finiteness_of_no_critical {a : Label} (h : ¬ CriticalShape a) :
    (shapeChart a).Finite ∧
    (∀ G ∈ shapeChart a, ∀ i j, IsAlgebraic ℚ (G i j)) ∧
    (∃ B : Set (Matrix Label Label ℂ), B.Finite ∧
      B ⊆ rawShapes ∧ ∀ G ∈ rawShapes, ∃ H ∈ B, Reciprocal.gaugeRelated G H) ∧
    (∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1) := by
  have hn := (noPole_iff_no_critical a).mpr h
  have hf := finite_chart_of_no_pole hn
  exact ⟨hf,fun _ hg => algebraic_of_no_pole hn hg,
    (finite_chart_iff_finite_classes a).mp hf,finite_physical_of_no_pole hn⟩

variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- Disjointness of the dyad spans suffices for the bound on a component.
The factorization can have any size equal to the true leading rank. -/
theorem StrictLeading.component_card (hs : StrictLeading A ρ) (c : ℚ →+* V)
    {κ : Type} [Fintype κ] {X : Matrix Label κ (IsLocalRing.ResidueField V)}
    {Y : Matrix κ Label (IsLocalRing.ResidueField V)}
    (fac : X * Y = A.leading) (hr : A.leading.rank = Fintype.card κ)
    {s : Finset Label} (hne : s.Nonempty)
    (hsep : Disjoint (Submodule.span (IsLocalRing.ResidueField V)
      (PoleMoments.dyad X Y '' (s : Set Label)))
      (Submodule.span (IsLocalRing.ResidueField V)
      (PoleMoments.dyad X Y '' (s : Set Label)ᶜ))) :
    2 * Module.finrank (IsLocalRing.ResidueField V)
      (Submodule.span (IsLocalRing.ResidueField V)
      (PoleMoments.dyad X Y '' (s : Set Label))) + 1 ≤ s.card := by
  letI := Gauge.residue_charZero c
  exact PoleMoments.leading_component_size fac hr hs.square hs.polarized hne hsep

end Sic4.SIC
