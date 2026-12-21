import Sic4.Basic
import Mathlib.Data.Complex.BigOperators

/-! Real Gram equality transfers complex row relations if the reference
columns and their conjugates are covered by a common set of representatives. -/
noncomputable section
namespace Sic4.Anchor
open Finset

variable {I A R : Type*}

def realGram [Fintype A] (F : Matrix I A ℂ) (i j : I) : ℝ :=
  ∑ p, (F i p * star (F j p)).re

def covers (V : Matrix I R ℂ) (F : Matrix I A ℂ) : Prop :=
  ∀ p, ∃ r : R, ∃ z : ℂ, ∀ i, F i p = z * V i r

variable [Fintype I]

private theorem expand_sq (v : I → ℂ) :
    Complex.normSq (∑ i, v i) = ∑ i, ∑ j, (v i * star (v j)).re := by
  calc
    _ = ((∑ i, v i) * star (∑ j, v j)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    _ = _ := by
      simp only [star_sum, sum_mul, mul_sum, Complex.re_sum]
      exact sum_comm

/-- Testing a vector together with its conjugate cancels the imaginary
part of its Gram matrix, even for complex row coefficients. -/
private theorem paired_sq (d v : I → ℂ) :
    Complex.normSq (∑ i, d i * v i) + Complex.normSq (∑ i, d i * star (v i)) =
      ∑ i, ∑ j, 2 * (d i * star (d j)).re * (v i * star (v j)).re := by
  rw [expand_sq, expand_sq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem paired_sum [Fintype A] (F : Matrix I A ℂ) (d : I → ℂ) :
    (∑ p, (Complex.normSq (∑ i, d i * F i p) +
      Complex.normSq (∑ i, d i * star (F i p)))) =
      ∑ i, ∑ j, 2 * (d i * star (d j)).re * realGram F i j := by
  simp only [paired_sq d (fun i => F i _), realGram, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem transfer_rows [Fintype A] (V : Matrix I R ℂ) (F₀ F : Matrix I A ℂ)
    (cov : covers V F₀)
    (bar : ∀ p, ∃ r : R, ∃ z : ℂ, ∀ i, star (F₀ i p) = z * V i r)
    (gram : realGram F = realGram F₀) (d : I → ℂ)
    (kill : ∀ r, ∑ i, d i * V i r = 0) :
    ∀ p, ∑ i, d i * F i p = 0 := by
  have hit (v : I → ℂ) (h : ∃ r : R, ∃ z : ℂ, ∀ i, v i = z * V i r) :
      ∑ i, d i * v i = 0 := by
    obtain ⟨r,z,hz⟩ := h
    calc
      _ = z * ∑ i, d i * V i r := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [hz, mul_left_comm]
      _ = 0 := by rw [kill, mul_zero]
  have zero : (∑ p, (Complex.normSq (∑ i, d i * F i p) +
      Complex.normSq (∑ i, d i * star (F i p)))) = 0 := by
    rw [paired_sum, gram, ← paired_sum]
    refine sum_eq_zero fun p _ => ?_
    rw [hit (fun i => F₀ i p) (cov p), hit (fun i => star (F₀ i p)) (bar p)]
    simp
  intro p
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))).mp zero p (mem_univ p)
  exact Complex.normSq_eq_zero.mp
    ((add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp h).1

theorem reconstruct [Fintype R] [DecidableEq R] (V : Matrix I R ℂ) (F : Matrix I A ℂ)
    (transfer : ∀ d : I → ℂ, (∀ r, ∑ i, d i * V i r = 0) →
      ∀ p, ∑ i, d i * F i p = 0)
    (Q : Matrix R I ℂ) (inv : Q * V = 1) :
    F = V * (Q * F) := by
  classical
  have rel : (1 - V * Q) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, inv, Matrix.mul_one, sub_self]
  have zero : (1 - V * Q) * F = 0 := by
    refine Matrix.ext fun i p => ?_
    exact transfer ((1 - V * Q : Matrix I I ℂ) i) (fun r => congrFun (congrFun rel i) r) p
  rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_zero] at zero

end Sic4.Anchor
