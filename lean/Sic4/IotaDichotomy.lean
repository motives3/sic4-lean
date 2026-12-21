import Sic4.IotaField

/-! The proper branch of the conditional edge-product bound. -/
noncomputable section
namespace Sic4.SIC
open IntermediateField Finset
open scoped Classical

variable (S : SIC)

/-- If the sign test passes, the only possible proper extension is
obtained by adjoining the imaginary unit. The degree is then exactly two. -/
theorem edge_field_dichotomy {a : Label}
    (h : S.squaredMark a = S.orientedField ∨ S.NoEvenDiscrepancy a) :
    S.orientedField = S.edgeProductField ∨
      (Complex.I ∉ S.edgeProductField ∧ Complex.I ∈ S.orientedField ∧
        S.edgeExtension = adjoin S.edgeProductField ({Complex.I} : Set ℂ) ∧
        Module.finrank S.edgeProductField S.edgeExtension = 2) := by
  by_cases same : S.orientedField = S.edgeProductField
  · exact Or.inl same
  right
  have out : Complex.I ∉ S.edgeProductField := by
    intro mem
    exact same (le_antisymm (S.descent_with_iota h S.edgeProductField mem
      (fun _ _ ij => S.mem_edgeProductField ij)) S.edgeProductField_le)
  have incl := S.edgeExtension_le_iota h
  have size := S.edge_index_le_two h
  haveI : Module.Finite S.edgeProductField S.edgeExtension := size.1
  have gt : 1 < Module.finrank S.edgeProductField S.edgeExtension := by
    by_contra! le
    have e : (⊥ : IntermediateField S.edgeProductField ℂ) = S.edgeExtension :=
      IntermediateField.eq_of_le_of_finrank_le bot_le (by
        rw [IntermediateField.finrank_bot]
        exact le)
    apply same
    apply le_antisymm _ S.edgeProductField_le
    intro z hz
    change z ∈ S.edgeExtension at hz
    rw [← e] at hz
    obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hz
    exact (show (x : ℂ) = z from hx) ▸ x.property
  have degree := le_antisymm size.2 (show 2 ≤ Module.finrank _ _ from gt)
  obtain ⟨L,mem,fin,bound⟩ := square_degree S.edgeProductField {Complex.I} (by
    intro z hz
    rw [mem_singleton.mp hz, Complex.I_sq]
    exact neg_mem (one_mem _))
  haveI : Module.Finite S.edgeProductField L := fin
  have sub : S.edgeExtension ≤ L := incl.trans (adjoin_le_iff.mpr (by
    rintro z (rfl : z = Complex.I)
    exact mem _ (mem_singleton_self _)))
  have full : S.edgeExtension = L := IntermediateField.eq_of_le_of_finrank_le sub (by
    rw [degree]
    simpa only [card_singleton,pow_one] using bound)
  have inside : Complex.I ∈ S.edgeExtension := by rw [full]; exact mem _ (mem_singleton_self _)
  refine ⟨out,inside,le_antisymm incl (adjoin_le_iff.mpr ?_),degree⟩
  rintro z (rfl : z = Complex.I)
  exact inside

/-- A common edge product field and marked square field together
suffice under the same test. -/
theorem oriented_of_squares_and_edges {a : Label}
    (h : S.squaredMark a = S.orientedField ∨ S.NoEvenDiscrepancy a)
    (F : Subfield ℂ) (power : ∀ i j, S.triple a i j ^ 2 ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F) : S.orientedField ≤ F := by
  rw [← S.orientedMark_eq a, orientedMark]
  apply Subfield.closure_le.mpr
  rintro _ ⟨i,j,rfl⟩
  apply complex_descent F _
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (R := F) (A := ℂ) ⟨_,power i j⟩
  intro σ fix
  apply S.signs_over_edges h σ (fun u v uv => fix _ (edge u v uv)) _ i j
  intro u v
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,fix _ (power u v)]

end Sic4.SIC
