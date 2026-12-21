import Sic4.DyadAssembly
import Sic4.DyadShared

/-! The two remaining cases at a strict pole. The split case contains
a subfamily of dyad dimension three with both factor ranks equal to two. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {P : Finset (Set ι)}

theorem Assembly.mixed (p : Assembly N P) :
    ∃ H ∈ P, 2 ≤ finrank F (rows N H) ∧ 2 ≤ finrank F (cols N H) := by
  by_contra none
  apply p.core.no_shared p.cover
  intro H hH
  refine ⟨(p.pieces H hH).moments,?_⟩
  rw [← rows_rank,← cols_rank]
  by_contra! h
  exact none ⟨H,hH,h.1,h.2⟩

theorem Assembly.plane (p : Assembly N P) : ∃ H ∈ P, MixedPlane N H := by
  rcases p.count with k|k
  · exact p.two_plane k
  obtain ⟨row,col⟩ := deletion_totals p.core p.cover
  obtain ⟨H,hH,r,c,s⟩ := mixed_four_budget P (fun H => finrank F (rows N H))
    (fun H => finrank F (cols N H)) (fun H => finrank F (space N H))
    (fun H => H.toFinset.card) p.pos p.factor p.size p.budget row col k p.mixed
  have a := p.pieces H hH
  exact ⟨H,hH,a.inside,a.outside,a.sep,a.moments,r,c,s⟩

/-- Connectivity here refers to a family of matrices under linear
dependence. It is not connectivity of the directed support. -/
def Alternatives (N : Matrix ι ι F) : Prop :=
  (¬ Splits N ∧ finrank F (space N Set.univ) = 7 ∧ 15 ≤ Fintype.card ι) ∨
    (Splits N ∧ ∃ P : Finset (Set ι), Assembly N P ∧ (P.card = 2 ∨ P.card = 4) ∧
      ∃ H ∈ P, MixedPlane N H)

end Sic4.DyadSplit

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleMoments PolePartition Matrix DyadSplit Module
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- No splitting assumption on the input. -/
theorem StrictLeading.alternatives (hs : StrictLeading A ρ) (c : ℚ →+* V) :
    Alternatives (coreMatrix A) := by
  by_cases sp : Splits (coreMatrix A)
  · obtain ⟨P,p⟩ := hs.assembly c sp
    exact .inr ⟨sp,P,p,p.count,p.plane⟩
  · exact .inl ⟨sp,hs.connected_seven c sp⟩

/-- The nontrivial-split implication in the original active coordinates. -/
theorem StrictLeading.plane_of_split (hs : StrictLeading A ρ) (c : ℚ →+* V)
    (sp : Splits (coreMatrix A)) :
    ∃ H : Set (activeRows A), MixedPlane (coreMatrix A) H ∧
      7 ≤ H.toFinset.card ∧
      ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank = 2 ∧
      ((coreMatrix A).submatrix id (Subtype.val : H → activeRows A)).rank = 2 := by
  obtain ⟨P,p⟩ := hs.assembly c sp
  obtain ⟨H,hH,h⟩ := p.plane
  have facts := h
  obtain ⟨_,_,_,_,r,d,s⟩ := facts
  have bound := (p.pieces H hH).size
  rw [s] at bound
  rw [rows_rank] at r
  rw [cols_rank] at d
  exact ⟨H,h,bound,r,d⟩

theorem alternatives_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : Gauge R V) (ρ : LogGroup V),
      (∀ i, R.gram a i = 1) ∧ StrictLeading A ρ ∧
      Restrictions (coreMatrix A) ∧ PoleCycles.Triangle (coreMatrix A) ∧
      Alternatives (coreMatrix A) := by
  obtain ⟨F,hF,hcl,W,c,B,T,d,hb,hs⟩ := critical_of_infinite hi
  exact ⟨F,hF,hcl,W,c,B,T,d,hb,hs,hs.restrictions c,hs.core_triangle c,hs.alternatives c⟩

end Sic4.SIC
