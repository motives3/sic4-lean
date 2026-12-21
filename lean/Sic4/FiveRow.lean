import Sic4.SixKernel

/-! Exchanging one interior row in the six-equation determinant. -/

noncomputable section
namespace Sic4.Five

open Sic4.Six Matrix
open scoped Matrix

def borderAt (A : Forms) (k : I) (x z a : Vec) (w : Row) : ℂ :=
  pair ((block A x z).updateRow k w) r s (left a) (right x)

private theorem placed (M : Block) (k : I) (ks : k ≠ s) (p a b : Row) :
    pair (M.updateRow s b) k r p a = pair (M.updateRow k p) r s a b := by
  unfold pair
  apply congrArg Matrix.det
  rw [updateRow_comm _ ks.symm, updateRow_comm _ rs.symm]

private theorem retained (M : Block) (k : I) (a b : Row) :
    pair (M.updateRow s b) k r ((M.updateRow s b) k) a = pair M r s a b := by
  unfold pair
  apply congrArg Matrix.det
  rw [updateRow_eq_self]
  exact updateRow_comm _ rs.symm _ _

/-- The five untouched interior rows annihilate the same column.
Exchanging the sixth row with the first border gives the identity. -/
theorem row_swap (A : Forms) (k : I) (kr : k ≠ r) (ks : k ≠ s)
    (x z a p : Vec)
    (h : ∀ i, i ≠ r → i ≠ s → i ≠ k → star x ⬝ᵥ (A i *ᵥ x) = 0) :
    (star x ⬝ᵥ (A k *ᵥ x)) * borderAt A k x z a (left p) =
      (p ⬝ᵥ x) * border A x z a - (a ⬝ᵥ x) * border A x z p := by
  let M := (block A x z).updateRow s (right x)
  let X : Row := Sum.elim x (0 : Vec)
  have mx (i : I) (ik : i ≠ k) (ir : i ≠ r) : M i ⬝ᵥ X = 0 := by
    unfold M X
    by_cases is' : i = s
    · subst i
      rw [updateRow_self, right_dot, dotProduct_zero]
    rw [updateRow_ne is', dot_block, h i ir is' ik, zero_dotProduct, add_zero]
  have dot : M k ⬝ᵥ X = star x ⬝ᵥ (A k *ᵥ x) := by
    unfold M X
    rw [updateRow_ne ks, dot_block, zero_dotProduct, add_zero]
  have inserted : pair M k r (left p) (left a) = borderAt A k x z a (left p) :=
    placed (block A x z) k ks (left p) (left a) (right x)
  have original (v : Vec) : pair M k r (M k) (left v) = border A x z v :=
    retained (block A x z) k (left v) (right x)
  have e := exchange M k r kr X mx (M k) (left p) (left a)
  rw [dot, inserted, original, original] at e
  unfold X at e
  rw [left_dot, left_dot] at e
  rw [neg_mul] at e
  exact (sub_eq_iff_eq_add.mp e).trans (by rw [add_comm, sub_eq_add_neg])

private def insertDet {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ) (k : J) :
    (J → ℂ) →ₗ[ℂ] ℂ where
  toFun w := (M.updateRow k w).det
  map_add' := det_updateRow_add M k
  map_smul' := det_updateRow_smul M k

private theorem insertDet_apply {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (k : J) (w : J → ℂ) :
    insertDet M k w = (M.updateRow k w).det := rfl

/-- At an interior slot the determinant depends linearly on the inserted row. -/
theorem row_linear (A : Forms) (k : I) (kr : k ≠ r) (ks : k ≠ s) (x z a : Vec) :
    ∃ L : Row →ₗ[ℂ] ℂ, ∀ w, borderAt A k x z a w = L w := by
  refine ⟨insertDet (((block A x z).updateRow r (left a)).updateRow s (right x)) k, ?_⟩
  intro w
  rw [insertDet_apply, borderAt, pair]
  apply congrArg Matrix.det
  rw [updateRow_comm _ kr, updateRow_comm _ ks]

end Sic4.Five
