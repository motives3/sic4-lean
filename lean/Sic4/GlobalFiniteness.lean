import Sic4.MixedExclusion
import Sic4.Equiangular

/-! Finiteness of unrestricted complex reciprocal Grams up to diagonal
similarity. The physical result even preserves all sixteen labels.
The proof gives neither a count of the classes nor transitivity. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PolePartition Matrix DyadSplit

/-- All valuation rings containing the rationals are covered. -/
theorem StrictLeading.impossible {K : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {A : Gauge R V} {ρ : LogGroup V}
    (hs : StrictLeading A ρ) (c : ℚ →+* V) : False := by
  obtain ⟨H,m,_⟩ := hs.mixed c
  exact m.impossible (hs.restrictions c)

theorem no_critical (a : Label) : ¬ CriticalShape a := by
  rintro ⟨K,hK,_,V,c,R,A,d,_,hs⟩
  exact hs.impossible c

theorem no_pole (a : Label) : NoShapePole a :=
  (noPole_iff_no_critical a).mpr (no_critical a)

/-- The normalized complex solution set is finite and all its entries are
algebraic. In particular Hermitian symmetry is unnecessary. -/
theorem global_finiteness (a : Label) :
    (shapeChart a).Finite ∧
    (∀ G ∈ shapeChart a, ∀ i j, IsAlgebraic ℚ (G i j)) ∧
    (∃ B : Set (Matrix Label Label ℂ), B.Finite ∧
      B ⊆ rawShapes ∧ ∀ G ∈ rawShapes, ∃ H ∈ B, Reciprocal.gaugeRelated G H) ∧
    (∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1) :=
  finiteness_of_no_critical (no_critical a)

theorem finite_chart (a : Label) :
    {G : Matrix (Fin 16) (Fin 16) ℂ | G.rank ≤ 4 ∧
      (∀ i, G i i = 1) ∧ (∀ i j, i ≠ j → G i j * G j i = 1/5) ∧
      ∀ j, G a j = 1}.Finite :=
  (global_finiteness a).1

theorem algebraic_triple (S : SIC) (a i j : Label) :
    IsAlgebraic ℚ (S.triple a i j) :=
  algebraic_triple_of_no_pole (no_pole a) S i j

theorem finite_labelled :
    ∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1 :=
  (global_finiteness 0).2.2.2

end Sic4.SIC

namespace Sic4
open Matrix
open scoped Matrix

/-- Finitely many configurations of distinct complex equiangular lines.
The common squared angle is a variable, and no group action is assumed. -/
theorem finite_equiangular :
    ∃ B : Set SIC, B.Finite ∧
    ∀ (v : Fin 16 → Fin 4 → ℂ) (c : ℝ),
      (∀ i, overlap (v i) (v i) = 1) →
      (∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c) →
      (∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) →
      c = 1/5 ∧ ∃ T ∈ B, ∃ U : Matrix (Fin 4) (Fin 4) ℂ, Uᴴ * U = 1 ∧
        ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • T.v i := by
  obtain ⟨B,hb,h⟩ := SIC.finite_labelled
  refine ⟨B,hb,?_⟩
  intro v c unit ang dis
  have hc := distinct_angle v c unit ang dis
  let S : SIC := ⟨v,unit,fun i j e => (ang i j e).trans hc⟩
  obtain ⟨T,ht,eq⟩ := h S
  exact ⟨hc,T,ht,eq⟩

end Sic4
