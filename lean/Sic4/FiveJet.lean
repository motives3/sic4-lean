import Sic4.FiveCorrection

/-! The derivative of a common mixed cubic on the first residual list
is the restriction of one linear form. A trace-zero root imposes
another equation on that same form. -/
noncomputable section
namespace Sic4.Five
open Sic4.Six Matrix Finset
open scoped Matrix

def boundary (A : Forms) (z w : Vec) : Prop :=
  z ≠ 0 ∧ w ≠ 0 ∧ w ⬝ᵥ z = 0 ∧
  ∀ i, i ≠ r → i ≠ s → i ≠ k → w ⬝ᵥ (A i *ᵥ z) = 0

theorem on_list (A : Forms) (N : Pencil) (S T : SIC)
    (hs : fits A N S T) (ht : fits A N T S) (i : Label) (hi : i ∈ (S.common T)ᶜ) :
    quart A N S T (star (S.v i)) (star (S.v i)) (star (S.v i)) (S.v i) =
      jet A N (S.v i) := by
  obtain ⟨e,f⟩ := hs i hi
  rw [corrected_sum A N S T hs ht]
  have zero : ∑ j ∈ (T.common S)ᶜ, corrected A N (star (S.v i)) (S.v i) (T.v j) = 0 := by
    refine sum_eq_zero fun j hj => corrected_off A N _ _ _ e f (ht j hj).1 (ht j hj).2
      (T.unit j) (S.unit i) ?_
    intro eq
    exact mem_compl.mp hi ((S.mem_common T i).mpr ⟨j,eq.symm⟩)
  rw [zero,sub_zero,sum_eq_single_of_mem i hi,corrected_diag A N _ (S.unit i)]
  intro j hj ne
  exact corrected_off A N _ _ _ e f (hs j hj).1 (hs j hj).2
    (S.unit j) (S.unit i) (fun eq => ne (S.independent.injective eq))

theorem at_boundary (A : Forms) (N : Pencil) (S T : SIC)
    (hs : fits A N S T) (ht : fits A N T S) (z w a : Vec)
    (b : boundary A z w) (az : a ⬝ᵥ z = 1) (van : w ⬝ᵥ (atVec N z *ᵥ z) = 0) :
    quart A N S T a a a z = 0 := by
  have rootz : ∀ i, i ≠ r → i ≠ s → w ⬝ᵥ (insertM A (atVec N z) i *ᵥ z) = 0 := by
    intro i ir is'
    by_cases h : i = k
    · subst i; rw [insertM,Function.update_self]; exact van
    rw [insertM,Function.update_of_ne h]
    exact b.2.2.2 i ir is' h
  have zero (U V : SIC) (h : fits A N U V) :
      ∑ i ∈ (U.common V)ᶜ, corrected A N a z (U.v i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨e,f⟩ := h i hi
    have row : ∀ j, j ≠ r → j ≠ s → j ≠ k →
        star (U.v i) ⬝ᵥ (insertM A (atVec N z) j *ᵥ U.v i) = 0 := by
      intro j jr js jk
      rw [insertM,Function.update_of_ne jk]
      exact e j jr js jk
    exact mul_eq_zero_of_right _ (killed_boundary _ _ kr ks _ _ _ _ w row rootz
      (U.unit i) b.2.2.1 b.2.1 az f (pol_dot A N _ _))
  rw [corrected_sum A N S T hs ht,zero S T hs,zero T S ht,sub_self]

theorem common_jet (A : Forms) (N : Pencil) (S T : SIC)
    (hs : fits A N S T) (ht : fits A N T S) :
    ∃ L : Vec →ₗ[ℂ] ℂ, (∀ i ∈ (S.common T)ᶜ, jet A N (S.v i) = L (S.v i)) ∧
      ∀ z w : Vec, boundary A z w → w ⬝ᵥ (atVec N z *ᵥ z) = 0 → L z = 0 := by
  obtain ⟨L,hL⟩ := factor A N S T hs ht
  refine ⟨L,fun i hi => ?_,fun z w b van => ?_⟩
  · rw [← hL (star (S.v i)) _ (S.unit i),on_list A N S T hs ht _ hi]
  · obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact b.1 (funext h)
    let a : Vec := Pi.single j (z j)⁻¹
    have az : a ⬝ᵥ z = 1 := by rw [show a = Pi.single j (z j)⁻¹ by rfl,single_dotProduct,inv_mul_cancel₀ hj]
    rw [← hL a _ az, at_boundary A N S T hs ht z w a b az van]

end Sic4.Five
