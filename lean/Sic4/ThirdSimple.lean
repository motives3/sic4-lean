import Sic4.ThirdQuintic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-! Two polynomial Bézout certificates for the positive-sign orbit polynomial.
Both hold before specializing q to the positive square root of five. -/

noncomputable section
namespace Sic4
open Polynomial Finset

set_option maxHeartbeats 800000 in
private theorem third_no_double (q x : ℂ) (hq : q^2 = 5)
    (hx : thirdPoly q 1 x = 0)
    (hd : 5*x^4 - 4*q*x^3 + 6*x^2 - 4*x + q = 0) : False := by
  unfold thirdPoly at hx
  have contra : (8:ℂ) = 0 := by
    linear_combination
      (q*(-140*x^3+90*x^2-56*x+55)-300*x^3+220*x^2-120*x+107)*hx +
      (q*(28*x^4-30*x^3+20*x^2-35*x+23)+60*x^4-72*x^3+42*x^2-71*x+55)*hd +
      (-28*x^7-30*x^6+24*x^5+27*x^4+32*x^3+36*x^2-20*x-23)*hq
  norm_num at contra

set_option maxHeartbeats 800000 in
private theorem third_no_opposite (q x : ℂ) (hq : q^2 = 5)
    (hx : thirdPoly q 1 x = 0) (hy : thirdPoly q 1 (-x) = 0) : False := by
  unfold thirdPoly at hx hy
  have contra : (16:ℂ) = 0 := by
    linear_combination
      -(q*(x^4+x^3+2*x^2+4*x)+x^4+5*x^3+4*x^2+2*x+8)*hx -
      (q*(x^4-x^3+2*x^2-4*x)+x^4-5*x^3+4*x^2-2*x+8)*hy -
      2*x^2*(x^6+2*x^4-x^2-4)*hq
  norm_num at contra

private def orbitPolynomial (q : ℂ) : ℂ[X] :=
  X^5 - C q * X^4 + C 2 * X^3 - C 2 * X^2 + C q * X - 1

private theorem third_derivative (q x : ℂ) :
    (derivative (orbitPolynomial q)).eval x =
       5*x^4 - 4*q*x^3 + 6*x^2 - 4*x + q := by
  unfold orbitPolynomial
  simp only [map_sub, map_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_one, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
  norm_num
  ring_nf
  simp

/-- A repeated value in any finite linear factorization annihilates the
formal derivative, with no restriction on the size of the index set. -/
private theorem derivative_zero {t : Finset Label} (z : Label → ℂ) {i j : Label}
    (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j) (eq : z i = z j) :
    (derivative (∏ k ∈ t, (X - C (z k)))).eval (z i) = 0 := by
  rw [← mul_prod_erase t (fun k => X - C (z k)) hi, derivative_mul, eval_add, eval_mul,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  have zero : (∏ k ∈ t.erase i, eval (z i) (X - C (z k))) = 0 := by
    apply Finset.prod_eq_zero_iff.mpr
    exact ⟨j, mem_erase.mpr ⟨hne.symm, hj⟩, by rw [eval_sub, eval_X, eval_C, eq, sub_self]⟩
  rw [zero, mul_zero]

theorem third_simple (t : Finset Label) (z : Label → ℂ)
    (h : ∀ X : ℂ, (∏ i ∈ t, (X - z i)) = thirdPoly (Real.sqrt 5) 1 X) :
    Set.InjOn z (↑t : Set Label) ∧ (∀ i ∈ t, ∀ j ∈ t, z i + z j ≠ 0) := by
  let q := (Real.sqrt 5 : ℂ)
  have hq : q^2 = 5 := by
    unfold q
    exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  have root (i : Label) (hi : i ∈ t) : thirdPoly q 1 (z i) = 0 := by
    unfold q
    rw [← h]
    exact Finset.prod_eq_zero_iff.mpr ⟨i, hi, sub_self _⟩
  constructor
  · have eq : (∏ i ∈ t, (X - C (z i))) = orbitPolynomial q := by
      letI : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
      apply Polynomial.funext
      intro x
      simp only [orbitPolynomial, eval_prod, eval_sub, eval_C, eval_X, eval_add, eval_mul,
        eval_pow, eval_one, h]
      simp [thirdPoly, q]
    intro i hi j hj he
    by_contra hn
    have hz := derivative_zero z hi hj hn he
    rw [eq, third_derivative] at hz
    exact third_no_double _ _ hq (root i hi) hz
  · intro i hi j hj he
    have ne : z j = -z i := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
    exact third_no_opposite _ _ hq (root i hi) (ne ▸ root j hj)

end Sic4
