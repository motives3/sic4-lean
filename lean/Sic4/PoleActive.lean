import Sic4.PoleWitness
import Sic4.PoleShortRank

/-! Removing inactive labels from a strict critical matrix. -/
noncomputable section
namespace Sic4.SIC
open PoleReduction PoleCycles PoleScale
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

open Classical in
def activeRows (D : Gauge R V) : Finset Label :=
  Finset.univ.filter fun i => ∃ j, D.leading i j ≠ 0

def coreMatrix (D : Gauge R V) :=
  D.leading.submatrix (Subtype.val : activeRows D → Label)
    (Subtype.val : activeRows D → Label)

theorem mem_activeRows (i : Label) : i ∈ activeRows A ↔ ∃ j, A.leading i j ≠ 0 := by
  simp [activeRows]

/-- Every retained label has a nonzero row and column, the original
two moments persist, and the rank is three or four. -/
theorem StrictLeading.active_core (hs : StrictLeading A ρ) (c : Ground V) :
    (activeRows A).Nonempty ∧
    (∀ i, ∃ j, coreMatrix A i j ≠ 0) ∧ (∀ j, ∃ i, coreMatrix A i j ≠ 0) ∧
    (∀ ⦃i j⦄, coreMatrix A i j ≠ 0 → coreMatrix A j i = 0) ∧
    coreMatrix A * coreMatrix A = 0 ∧
    (∀ a b u v, ∑ i, (coreMatrix A a i * coreMatrix A i b) *
      (coreMatrix A u i * coreMatrix A i v) = 0) ∧
    3 ≤ (coreMatrix A).rank ∧ (coreMatrix A).rank ≤ 4 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, A.leading i j ≠ 0 := by
    rcases hs.cycle with ⟨i,j,_,e,_⟩|⟨_,i,j,_,_,e,_⟩ <;> exact ⟨i,j,e⟩
  let a : activeRows A := ⟨i,(mem_activeRows _).mpr ⟨j,hij⟩⟩
  have row (x : activeRows A) : ∃ y, coreMatrix A x y ≠ 0 := by
    obtain ⟨y,hy⟩ := (mem_activeRows _).mp x.property
    exact ⟨⟨y,(mem_activeRows _).mpr ((hs.active y).mpr ⟨x,hy⟩)⟩,hy⟩
  have col (y : activeRows A) : ∃ x, coreMatrix A x y ≠ 0 := by
    obtain ⟨x,hx⟩ := (hs.active y).mp ((mem_activeRows _).mp y.property)
    exact ⟨⟨x,(mem_activeRows _).mpr ⟨y,hx⟩⟩,hx⟩
  have ori : ∀ ⦃x y⦄, coreMatrix A x y ≠ 0 → coreMatrix A y x = 0 :=
    fun _ _ h => hs.oriented h
  have rm := A.restricted_moments c hs.vanishes (activeRows A) (by
    intro k hk x y
    have e : A.leading k y = 0 := by
      by_contra ht
      exact hk ((mem_activeRows _).mpr ⟨y,ht⟩)
    rw [e,mul_zero])
  have upper : (coreMatrix A).rank ≤ 4 := A.leading_submatrix_rank_le _ _
  refine ⟨⟨a,a.property⟩,row,col,ori,rm.1,rm.2,?_,upper⟩
  obtain ⟨b,ab⟩ := row a
  obtain ⟨d,bd⟩ := row b
  obtain ⟨e,de⟩ := row d
  obtain ⟨f,ef⟩ := row e
  obtain ⟨g,fg⟩ := row f
  rcases shortCycle upper ori ab bd de ef fg with ht|hq
  · exact triangle_rank ori ht
  · exact le_trans (by decide : 3 ≤ 4) (quadrangle_rank ori hq)

/-- The lower rank case forces all three complete directed rectangles. -/
theorem StrictLeading.rank_alternative (hs : StrictLeading A ρ) (c : Ground V) :
    (coreMatrix A).rank = 4 ∨ ((coreMatrix A).rank = 3 ∧
      ∃ U W Z : Set (activeRows A), U.Nonempty ∧ W.Nonempty ∧ Z.Nonempty ∧
        Disjoint U W ∧ Disjoint U Z ∧ Disjoint W Z ∧
        (∀ i, i ∈ U ∨ i ∈ W ∨ i ∈ Z) ∧
        ∀ i j, coreMatrix A i j ≠ 0 ↔
          (i ∈ U ∧ j ∈ W) ∨ (i ∈ W ∧ j ∈ Z) ∨ (i ∈ Z ∧ j ∈ U)) := by
  obtain ⟨⟨i,hi⟩,row,col,ori,_,_,lo,up⟩ := hs.active_core c
  letI : Nonempty (activeRows A) := ⟨⟨i,hi⟩⟩
  by_cases h : (coreMatrix A).rank = 4
  · exact .inl h
  have hr : (coreMatrix A).rank = 3 := by omega
  exact .inr ⟨hr,rank_three_partition ori hr.le row col⟩

end Sic4.SIC
