import Sic4.FlipTranslate
import Sic4.FlipRealize
import Sic4.FlipFiber

/-! A proper extension is witnessed by precisely two labelled
unitary classes over the same marked square table. -/
namespace Sic4.SIC
variable (S : SIC)

/-- A field map acting by signs has a physical image. -/
theorem physical_sign_image (a : Label) (σ : ℂ →+* ℂ) (act : S.SignAction a σ) :
    ∃ T : SIC, ∀ i j, T.triple a i j = σ (S.triple a i j) := by
  obtain ⟨M,rt,diag,pair,herm,h⟩ := S.signed_image a σ act
  obtain ⟨T,e⟩ := realize_reciprocal M rt diag pair herm
  subst M
  exact ⟨T,h⟩

/-- At each mark the two classes, when the field extension is proper,
are exchanged by an embedding fixing the entire square field. -/
theorem two_square_classes (a : Label) (proper : S.squaredMark a ≠ S.orientedField) :
    ∃ T : SIC, ¬ S.EquivalentVia T 1 ∧
      (∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) ∧
      (∃ σ : ℂ →+* ℂ, (∀ z ∈ S.squaredMark a, σ z = z) ∧
        ∀ i j, σ (S.triple a i j) = T.triple a i j ∧ σ (T.triple a i j) = S.triple a i j) ∧
      ∀ U : SIC, (∀ i j, U.triple a i j ^ 2 = S.triple a i j ^ 2) →
        S.EquivalentVia U 1 ∨ T.EquivalentVia U 1 := by
  obtain ⟨σ,fix,i,j,moved⟩ := S.moving_embedding proper
  have act := S.signs_of_fixed_squares σ fix
  obtain ⟨T,e⟩ := S.physical_sign_image a σ act
  have diff : ¬ S.EquivalentVia T 1 := by
    intro same
    have u : S.triple a i j = T.triple a i j :=
      (S.equivalentVia_iff_triple T 1 a).mp same i j
    exact moved ((e i j).symm.trans u.symm)
  have sq (x y) : T.triple a x y ^ 2 = S.triple a x y ^ 2 := by
    rw [e,← map_pow,fix _ (S.mem_squaredMark a x y)]
  refine ⟨T,diff,sq,⟨σ,fix,fun x y => ⟨(e x y).symm,?_⟩⟩,?_⟩
  · rw [e]
    rcases act x y with q|q
    · rw [q,q]
    rw [q,map_neg,q,neg_neg]
  intro U hu
  by_cases same : S.EquivalentVia U 1
  · exact Or.inl same
  exact Or.inr (S.square_fiber_unique T U a proper sq hu diff same)

end Sic4.SIC
