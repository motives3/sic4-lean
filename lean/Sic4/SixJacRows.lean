import Sic4.SixDelta

/-! Vanishing and summation identities for the six-row Jacobian. -/

noncomputable section
namespace Sic4.Six

open Matrix Finset
open scoped Matrix

private def insertDet {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (u : J) : (J → ℂ) →ₗ[ℂ] ℂ where
  toFun y := (M.updateRow u y).det
  map_add' := det_updateRow_add M u
  map_smul' := det_updateRow_smul M u

private theorem insertDet_apply {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (u : J) (y : J → ℂ) :
    insertDet M u y = (M.updateRow u y).det := rfl

private theorem insert_zero {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (u v : J) (ne : u ≠ v) : insertDet M u (M v) = 0 :=
  det_updateRow_eq_zero ne.symm

private def gradRow (x : Vec) : Mat →ₗ[ℂ] Row where
  toFun B := Sum.elim (star x ᵥ* B) (B *ᵥ x)
  map_add' A B := by
    funext j
    cases j <;> simp [vecMul_add, add_mulVec]
  map_smul' t A := by
    funext j
    cases j <;> simp [vecMul_smul, smul_mulVec]

private def full (A : Forms) (x : Vec) : Block :=
  ((block A x x).updateRow r (left (star x))).updateRow s (right x)

private def response (A : Forms) (x : Vec) (u : I) : Mat →ₗ[ℂ] ℂ :=
  (insertDet (full A x) u).comp (gradRow x)

private theorem response_one (A : Forms) (x : Vec) (u : I) (ur : u ≠ r) (us : u ≠ s) :
    response A x u 1 = 0 := by
  have grad : gradRow x 1 = full A x r + full A x s := by
    unfold full
    rw [updateRow_ne rs, updateRow_self, updateRow_self]
    funext j
    cases j <;> simp [gradRow, left, right]
  rw [response, LinearMap.comp_apply, grad, map_add, insert_zero _ u r ur, insert_zero _ u s us, add_zero]

private theorem grad_P (S : SIC) (i : Label) : gradRow (S.v i) (S.P i) = gradRow (S.v i) 1 := by
  have unit : star (S.v i) ⬝ᵥ S.v i = 1 := S.unit i
  funext j
  cases j <;> simp [gradRow, SIC.P, vecMul_vecMulVec, vecMulVec_mulVec, unit]

private theorem jac_update (S : SIC) (t : I → Label) (x : Vec) (u : I)
    (ur : u ≠ r) (us : u ≠ s) (k : Label) :
    jac (measure S (Function.update t u k)) x =
      5 * response (measure S t) x u (S.P k) := by
  let A := measure S t
  let B := (5 : ℂ) • S.P k - 1
  have eq : full (measure S (Function.update t u k)) x =
      (full A x).updateRow u (gradRow x B) := by
    ext i j
    by_cases iu : i = u
    · subst i
      unfold full
      rw [updateRow_ne us, updateRow_ne ur, updateRow_self]
      simp only [block, Matrix.of_apply, measure, Function.update_self]
      rfl
    rw [updateRow_ne iu]
    unfold full
    by_cases h : i = s
    · subst i
      rw [updateRow_self, updateRow_self]
    rw [updateRow_ne h, updateRow_ne h]
    by_cases g : i = r
    · subst i
      rw [updateRow_self, updateRow_self]
    rw [updateRow_ne g, updateRow_ne g]
    simp only [block, Matrix.of_apply, A, measure, Function.update_of_ne iu]
  have h : jac (measure S (Function.update t u k)) x = response A x u B := by
    unfold jac border pair response
    rw [LinearMap.comp_apply, insertDet_apply]
    unfold full at eq ⊢
    exact congrArg Matrix.det eq
  rw [h, show B = (5 : ℂ) • S.P k - 1 by rfl, map_sub, map_smul, response_one _ _ _ ur us,
    sub_zero, smul_eq_mul]

/-- A measurement at the evaluation point duplicates a linear combination
of the two border rows. -/
theorem jac_hit (S : SIC) (t : I → Label) (i : Label) (hit : ¬ away t i) :
    jac (measure S t) (S.v i) = 0 := by
  unfold away at hit
  push_neg at hit
  obtain ⟨u, ur, us, hu⟩ := hit
  have eq := jac_update S t (S.v i) u ur us i
  rw [show Function.update t u i = t by rw [hu, Function.update_eq_self]] at eq
  have h : response (measure S t) (S.v i) u (S.P i) = response (measure S t) (S.v i) u 1 := by
    simp only [response, LinearMap.comp_apply, grad_P]
  rw [eq, h, response_one _ _ _ ur us, mul_zero]

/-- Summing over the label at one interior row produces a linear
combination of the two border rows. -/
theorem jac_sum (S : SIC) (t : I → Label) (i : Label) (u : I) (ur : u ≠ r) (us : u ≠ s) :
    (∑ k : Label, jac (measure S (Function.update t u k)) (S.v i)) = 0 := by
  simp_rw [jac_update S t (S.v i) u ur us]
  rw [← Finset.mul_sum, ← map_sum, S.tight, map_smul, response_one _ _ _ ur us,
    smul_zero, mul_zero]

end Sic4.Six
