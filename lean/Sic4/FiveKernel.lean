import Sic4.SixKernel

/-! A rank-one correction of the bordered determinant at the sixth row. -/
noncomputable section
namespace Sic4.Five
open Sic4.Six Matrix
open scoped Matrix

private theorem killed_general (A : Forms) (k : I) (kr : k ≠ r) (ks : k ≠ s)
    (x z a d w : Vec)
    (hx : ∀ i, i ≠ r → i ≠ s → i ≠ k → star x ⬝ᵥ (A i *ᵥ x) = 0)
    (hz : ∀ i, i ≠ r → i ≠ s → w ⬝ᵥ (A i *ᵥ z) = 0) (ux : overlap x x = 1)
    (ne : w ≠ (x ⬝ᵥ w) • star x ∨
      (x ⬝ᵥ w ≠ 0 ∧ (a ⬝ᵥ x) • z ≠ (a ⬝ᵥ z) • x))
    (dx : d ⬝ᵥ x = 0) (dz : d ⬝ᵥ z = star x ⬝ᵥ (A k *ᵥ x)) :
    pair ((block A x z).updateRow k ((a ⬝ᵥ x) • block A x z k + (a ⬝ᵥ z) • left d))
      r s (left a) (right x) = 0 := by
  by_cases ax : a ⬝ᵥ x = 0
  · have nz : Sum.elim x (0 : Vec) ≠ (0 : Row) := by
      intro e
      have ex : x = 0 := funext fun i => congrFun e (Sum.inl i)
      rw [overlap, ex, dotProduct_zero] at ux
      exact zero_ne_one ux
    refine pair_zero_of_kernel _ _ _ rs _ nz ?_ _ _
      (by rw [left_dot, ax]) (by rw [right_dot, dotProduct_zero])
    intro i ir is'
    by_cases ik : i = k
    · subst i
      rw [updateRow_self, ax, zero_smul, zero_add, smul_dotProduct, left_dot, dx, smul_zero]
    · rw [updateRow_ne ik, dot_block, hx i ir is' ik, zero_dotProduct, add_zero]
  let e := x ⬝ᵥ w
  let u := e • ((a ⬝ᵥ x) • z - (a ⬝ᵥ z) • x)
  let v := (a ⬝ᵥ x) • (w - e • star x)
  have nz : Sum.elim u v ≠ (0 : Row) := by
    intro eq
    rcases ne with n | ⟨h,n⟩
    · have z0 : v = 0 := funext fun i => congrFun eq (Sum.inr i)
      exact n (sub_eq_zero.mp ((smul_eq_zero.mp z0).resolve_left ax))
    · have z0 : u = 0 := funext fun i => congrFun eq (Sum.inl i)
      exact n (sub_eq_zero.mp ((smul_eq_zero.mp z0).resolve_left h))
  have row (i : I) (ir : i ≠ r) (is' : i ≠ s) :
      block A x z i ⬝ᵥ Sum.elim u v = -e * (a ⬝ᵥ z) * (star x ⬝ᵥ (A i *ᵥ x)) := by
    dsimp only [u,v]
    rw [dot_block, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_smul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_dotProduct, sub_dotProduct,
      hz i ir is', smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  refine pair_zero_of_kernel _ _ _ rs _ nz ?_ _ _ ?_ ?_
  · intro i ir is'
    by_cases ik : i = k
    · subst i
      rw [updateRow_self, add_dotProduct, smul_dotProduct, smul_dotProduct,
        row k kr ks, left_dot]
      dsimp only [u]
      rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, dx, dz]
      simp only [smul_eq_mul]
      ring
    · rw [updateRow_ne ik, row i ir is', hx i ir is' ik, mul_zero]
  · dsimp only [u]
    rw [left_dot, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  · dsimp only [v]
    unfold overlap at ux
    rw [right_dot, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_comm x (star x),
      ux, smul_eq_mul, smul_eq_mul, mul_one]
    dsimp only [e]
    simp

theorem killed (A : Forms) (k : I) (kr : k ≠ r) (ks : k ≠ s)
    (x z a d : Vec)
    (hx : ∀ i, i ≠ r → i ≠ s → i ≠ k → star x ⬝ᵥ (A i *ᵥ x) = 0)
    (hz : root A z) (ux : overlap x x = 1) (uz : overlap z z = 1)
    (ne : vecMulVec x (star x) ≠ vecMulVec z (star z))
    (dx : d ⬝ᵥ x = 0) (dz : d ⬝ᵥ z = star x ⬝ᵥ (A k *ᵥ x)) :
    pair ((block A x z).updateRow k ((a ⬝ᵥ x) • block A x z k + (a ⬝ᵥ z) • left d))
      r s (left a) (right x) = 0 := by
  refine killed_general A k kr ks x z a d (star z) hx hz ux (.inl ?_) dx dz
  intro eq
  let e := x ⬝ᵥ star z
  have l : z = star e • x := by
    funext i
    have h := congrArg (fun w : Vec => star (w i)) eq
    simpa only [e, Pi.smul_apply, Pi.star_apply, smul_eq_mul, StarMul.star_mul, star_star,
      mul_comm] using h
  have w : e * star e = 1 := by
    unfold overlap at ux uz
    change star z = e • star x at eq
    rw [eq, l, smul_dotProduct, dotProduct_smul, ux, smul_eq_mul, smul_eq_mul, mul_one] at uz
    exact uz
  apply ne
  change star z = e • star x at eq
  rw [eq, l]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(x i * star x j) * w

theorem killed_boundary (A : Forms) (k : I) (kr : k ≠ r) (ks : k ≠ s)
    (x z a d w : Vec)
    (hx : ∀ i, i ≠ r → i ≠ s → i ≠ k → star x ⬝ᵥ (A i *ᵥ x) = 0)
    (hz : ∀ i, i ≠ r → i ≠ s → w ⬝ᵥ (A i *ᵥ z) = 0)
    (ux : overlap x x = 1) (wz : w ⬝ᵥ z = 0) (nw : w ≠ 0) (az : a ⬝ᵥ z = 1)
    (dx : d ⬝ᵥ x = 0) (dz : d ⬝ᵥ z = star x ⬝ᵥ (A k *ᵥ x)) :
    pair ((block A x z).updateRow k ((a ⬝ᵥ x) • block A x z k + (a ⬝ᵥ z) • left d))
      r s (left a) (right x) = 0 := by
  refine killed_general A k kr ks x z a d w hx hz ux ?_ dx dz
  by_cases h : x ⬝ᵥ w = 0
  · left
    rwa [h, zero_smul]
  right
  refine ⟨h, ?_⟩
  intro eq
  have t := congrArg (fun y : Vec => w ⬝ᵥ y) eq
  dsimp only at t
  rw [dotProduct_smul, dotProduct_smul, az, one_smul, wz, smul_zero, dotProduct_comm w x] at t
  exact h t.symm

theorem killed_self (A : Forms) (k : I) (kr : k ≠ r) (ks : k ≠ s)
    (x a d : Vec) (hx : root A x) (ux : overlap x x = 1)
    (ax : a ⬝ᵥ x = 1) (dx : d ⬝ᵥ x = 0) :
    pair ((block A x x).updateRow k (block A x x k + left d)) r s (left a) (right x) =
    pair ((block A x x).updateRow k (block A x x k + left d)) r s (left (star x)) (right x) := by
  have ker : ∀ i, i ≠ r → i ≠ s →
      ((block A x x).updateRow k (block A x x k + left d)) i ⬝ᵥ Sum.elim x (0 : Vec) = 0 := by
    intro i ir is'
    by_cases ik : i = k
    · subst i
      rw [updateRow_self, add_dotProduct, dot_block, hx k kr ks, zero_dotProduct, left_dot, dx,
        add_zero, add_zero]
    · rw [updateRow_ne ik, dot_block, hx i ir is', zero_dotProduct, add_zero]
  have h := exchange _ _ _ rs _ ker (left (star x)) (left a) (right x)
  unfold overlap at ux
  rw [left_dot, left_dot, right_dot, dotProduct_zero, neg_zero, zero_mul,
    ax, ux, one_mul, one_mul] at h
  exact sub_eq_zero.mp h

end Sic4.Five
