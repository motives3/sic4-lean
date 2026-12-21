import Sic4.FiveInput

/-! A sixth common label determines a completion under the Jacobian test. -/

noncomputable section
namespace Sic4.Five

open Matrix Sic4.Six Finset

/-- Every extension by a sixth label has two unequal off-anchor Jacobians. -/
def uneven (S : SIC) (t : I → Label) : Prop :=
  ∀ b : Label, b ∉ base t → ∃ i j : Label,
    away (Function.update t k b) i ∧ away (Function.update t k b) j ∧
    jac (measure S (Function.update t k b)) (S.v i) ≠
      jac (measure S (Function.update t k b)) (S.v j)

/-- Apply the six-label test to any extra common projector. -/
theorem extend_common (S T : SIC) (fs : S.FullSpark4) (t : I → Label)
    (h : base t ⊆ S.common T) (extra : base t ≠ S.common T) (une : uneven S t) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := by
  obtain ⟨b, hb, nb⟩ := (ssubset_iff_of_subset h).mp (Finset.ssubset_iff_subset_ne.mpr ⟨h, extra⟩)
  obtain ⟨i, j, hi, hj, ne⟩ := une b nb
  apply (six_test S fs (Function.update t k b) i j hi hj ne).2 T
  intro u hu
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hu
  by_cases lk : l = k
  · subst l
    rw [Function.update_self]
    exact hb
  rw [Function.update_of_ne lk]
  exact h (mem_image_of_mem t (mem_erase.mpr ⟨lk, hl⟩))

end Sic4.Five
