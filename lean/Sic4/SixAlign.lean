import Sic4.SignSpan
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! Unitary alignment of a Gram block containing a basis. -/
noncomputable section
namespace Sic4.Six
open Finset Matrix
open scoped Matrix

/-- Agreement of all inner products on the selected labels determines
a unitary on the ambient space when four selected columns span it. -/
theorem align_gram (S : SIC) (fs : S.FullSpark4) (B : Finset Label)
    (hb : 4 ≤ B.card) (v : Label → Vec)
    (e : ∀ i ∈ B, ∀ j ∈ B, overlap (v i) (v j) = overlap (S.v i) (S.v j)) :
    ∃ U : Mat, Uᴴ * U = 1 ∧ ∀ i ∈ B, U *ᵥ v i = S.v i := by
  have card : Fintype.card (Fin 4) ≤ Fintype.card B := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hb
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le card
  let p (i : Fin 4) := (ι i).val
  have inj : Function.Injective p := Subtype.val_injective.comp ι.injective
  have mem (i) : p i ∈ B := (ι i).property
  let X : Mat := Matrix.of fun k i => S.v (p i) k
  let A : Mat := Matrix.of fun k i => v (p i) k
  have gram : Aᴴ * A = Xᴴ * X := by
    ext i j
    exact e (p i) (mem i) (p j) (mem j)
  have xu : IsUnit X := Matrix.linearIndependent_cols_iff_isUnit.mp (fs p inj)
  have hu : IsUnit Xᴴ := isUnit_star.mpr xu
  have nd := (Matrix.isUnit_iff_isUnit_det Xᴴ).mp hu
  let U := (Xᴴ)⁻¹ * Aᴴ
  have lift : Xᴴ * U = Aᴴ := Matrix.mul_nonsing_inv_cancel_left _ _ nd
  refine ⟨U, ?_, ?_⟩
  · apply Matrix.mul_eq_one_comm.mp
    have eq : Xᴴ * (U * Uᴴ) * X = Xᴴ * X := by
      rw [← Matrix.mul_assoc, lift, Matrix.mul_assoc, ← gram]
      have h := congrArg Matrix.conjTranspose lift
      rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
      rw [h]
    apply hu.mul_left_cancel
    apply xu.mul_right_cancel
    rw [Matrix.mul_one, eq]
  · intro j hj
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    change Xᴴ *ᵥ (U *ᵥ v j) = Xᴴ *ᵥ S.v j
    rw [Matrix.mulVec_mulVec, lift]
    funext i
    exact e (p i) (mem i) j hj

end Sic4.Six
