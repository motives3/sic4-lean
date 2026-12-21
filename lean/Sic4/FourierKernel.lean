import Sic4.FourierScalars
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The three-point Fourier block. The internal sum is evaluated in the
character basis, with the same formula for repeated and distinct indices. -/

noncomputable section
namespace Sic4.FourierKernel

open Finset
variable {K : Type*} [Field K] {e k : K}

def mode (e : K) : Fin 3 → K := ![1,e^2,e]

def H (e k : K) (i j : Fin 3) : K := k + (1-k) * (mode e i / mode e j)

theorem mode_cube (he : e^2+e+1 = 0) (i : Fin 3) : (mode e i)^3 = 1 := by
  have hc := FourierScalars.cube_eq_one he
  fin_cases i
  · exact one_pow 3
  · change (e^2)^3 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  · exact hc

theorem mode_ne (he : e^2+e+1 = 0) (i : Fin 3) : mode e i ≠ 0 := by
  intro h
  have h₃ := mode_cube he i
  simp [h] at h₃

theorem mode01 (he : e^2+e+1 = 0) : mode e 0 / mode e 1 = e := by
  apply (div_eq_iff (mode_ne he 1)).mpr
  change 1 = e * e^2
  rw [← pow_succ', FourierScalars.cube_eq_one he]

theorem mode12 (he : e^2+e+1 = 0) : mode e 1 / mode e 2 = e := by
  apply (div_eq_iff (mode_ne he 2)).mpr
  change e^2 = e*e
  exact pow_two e

theorem mode20 (he : e^2+e+1 = 0) : mode e 2 / mode e 0 = e := by
  apply (div_eq_iff (mode_ne he 0)).mpr
  exact (mul_one e).symm

theorem mode_inv (he : e^2+e+1 = 0) (i : Fin 3) : (mode e i)⁻¹ = (mode e i)^2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', mode_cube he]

private theorem vanish (he : e^2+e+1 = 0) :
    (∑ x : Fin 3, mode e x) = 0 ∧ (∑ x : Fin 3, (mode e x)^2) = 0 := by
  constructor
  · simp [Fin.sum_univ_succ, mode]
    linear_combination he
  · simp [Fin.sum_univ_succ, mode]
    linear_combination he + e * FourierScalars.cube_eq_one he

private theorem product (A B C D E F m : K) (hm : m^3 = 1) :
    (A+B*m+C*m^2)*(D+E*m+F*m^2) =
      (A*D+B*F+C*E) + (A*E+B*D+C*F)*m + (A*F+B*E+C*D)*m^2 := by
  linear_combination (B*F+C*E+C*F*m)*hm

/-- Only the trivial character contributes to the sum of the product. -/
theorem character_sum (he : e^2+e+1 = 0) (A B C D E F : K) :
    (∑ x : Fin 3, (A+B*mode e x+C*(mode e x)^2)*(D+E*mode e x+F*(mode e x)^2)) =
      3*(A*D+B*F+C*E) := by
  obtain ⟨h₁,h₂⟩ := vanish he
  simp_rw [fun x => product A B C D E F (mode e x) (mode_cube he x)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h₁, h₂]
  simp

private theorem two_step (he : e^2+e+1 = 0) (k : K) (i j x : Fin 3) :
    H e k i x * H e k x j =
      (k^2+(1-k)^2*mode e i*(mode e j)⁻¹) +
      (k*(1-k)*(mode e j)⁻¹)*mode e x + (k*(1-k)*mode e i)*(mode e x)^2 := by
  unfold H
  rw [div_eq_mul_inv, div_eq_mul_inv, mode_inv he x]
  linear_combination (1-k)^2*mode e i*(mode e j)⁻¹*mode_cube he x

theorem internal (he : e^2+e+1 = 0) (k : K) (i j l h : Fin 3) :
    (∑ x : Fin 3, H e k i x * H e k x j * (H e k l x * H e k x h)) =
    3*((k^2+(1-k)^2*mode e i*(mode e j)⁻¹)*(k^2+(1-k)^2*mode e l*(mode e h)⁻¹) +
      (k*(1-k)*(mode e j)⁻¹)*(k*(1-k)*mode e l) +
      (k*(1-k)*mode e i)*(k*(1-k)*(mode e h)⁻¹)) := by
  simp_rw [two_step he]
  exact character_sum he _ _ _ _ _ _

private theorem eliminate (hk : 15*k*(1-k) = 4) (a b c d : K) :
    20 * ((k + (1-k)*(a*b)) * (k + (1-k)*(c*d)) +
          (k + (1-k)*(a*d)) * (k + (1-k)*(c*b))) -
    25 * (3*((k^2+(1-k)^2*a*b)*(k^2+(1-k)^2*c*d) +
      (k*(1-k)*b)*(k*(1-k)*c) + (k*(1-k)*a)*(k*(1-k)*d))) =
    (4 + 5*k) + (9 - 5*k) * (a*b) * (c*d) := by
  linear_combination
    (5*k^2 + 5*k + 1 + (5*(1-k)^2 + 5*(1-k) + 1)*a*b*c*d -
      5*k*(1-k)*(a*b+c*d+a*d+c*b))*hk

/-- The neutral moment identity after subtraction of all three internal terms. -/
theorem neutral (he : e^2+e+1 = 0) (hk : 15*k*(1-k) = 4) (i j l h : Fin 3) :
    20 * (H e k i j * H e k l h + H e k i h * H e k l j) -
    25 * (∑ x : Fin 3, H e k i x * H e k x j * (H e k l x * H e k x h)) =
    (4 + 5*k) + (9 - 5*k) * (mode e i / mode e j) * (mode e l / mode e h) := by
  rw [internal he k]
  simp only [H, div_eq_mul_inv]
  exact eliminate hk _ _ _ _

end Sic4.FourierKernel
