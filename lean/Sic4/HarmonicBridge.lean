import Sic4.Harmonic51
import Sic4.Harmonic42
import Sic4.MarkedLower

/-! The two spherical kernels on the projected Gram matrix. The marked
row and column contribute zero, and each other diagonal contributes one. -/

noncomputable section
namespace Sic4.SIC
open Finset

private theorem re_square (z : ℂ) :
    (z ^ 2).re = 2 * z.re ^ 2 - Complex.normSq z := by
  rw [sq z, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem re_fourth (z : ℂ) :
    (z ^ 4).re = 2 * (2 * z.re ^ 2 - Complex.normSq z) ^ 2 - Complex.normSq z ^ 2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, re_square, re_square, map_pow]

private theorem inverse_phase (z t : ℂ) (h : 1 + 4 * z = (Real.sqrt 5 : ℂ) * t)
    (hu : Complex.normSq t = 1) :
    z.re = (Real.sqrt 5 * t.re - 1)/4 ∧ Complex.normSq z = (3 - Real.sqrt 5 * t.re)/8 := by
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  norm_num [Complex.mul_re, Complex.mul_im] at hx hy
  rw [Complex.normSq_apply] at hu ⊢
  constructor
  · linear_combination hx / 4
  · linear_combination
      ((4 * z.re + Real.sqrt 5 * t.re - 1) * hx +
       (4 * z.im + Real.sqrt 5 * t.im) * hy +
       (t.re ^ 2 + t.im ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) + 5 * hu) / 16

private theorem kernel51 (z : ℂ) :
    ((7/2:ℂ)*z^5*(star z)^1 - (5/2)*z^4*(star z)^0).re =
    (7/2 * Complex.normSq z - 5/2) * (z^4).re := by
  have h : (7/2:ℂ)*z^5*(star z)^1 - (5/2)*z^4*(star z)^0 =
      ((7/2 * Complex.normSq z - 5/2 : ℝ) : ℂ) * z^4 := by
    push_cast
    rw [← Complex.mul_conj, Complex.star_def]
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem kernel42 (z : ℂ) :
    ((7:ℂ)*z^4*(star z)^2 - 8*z^3*(star z)^1 + 2*z^2*(star z)^0).re =
    (7 * Complex.normSq z ^ 2 - 8 * Complex.normSq z + 2) * (z^2).re := by
  have h : (7:ℂ)*z^4*(star z)^2 - 8*z^3*(star z)^1 + 2*z^2*(star z)^0 =
      ((7 * Complex.normSq z ^ 2 - 8 * Complex.normSq z + 2 : ℝ) : ℂ) * z^2 := by
    push_cast
    rw [← Complex.mul_conj, Complex.star_def]
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

variable (S : SIC) (a : Label)

theorem harmonic51_phase (i j : Label) (hi : i ≠ a) (hj : j ≠ a) (hne : i ≠ j) :
    harmonic51 (S.markedPhase a i j).re =
    ((7/2:ℂ)*S.Z a i j^5*(star (S.Z a i j))^1 - (5/2)*S.Z a i j^4*(star (S.Z a i j))^0).re := by
  obtain ⟨hx,hn⟩ := inverse_phase _ _ (S.Z_phase a i j hi hj hne)
    (S.marked_unit a i j hi hj hne.symm)
  rw [kernel51, re_fourth, hx, hn]
  let q := Real.sqrt 5
  let x := (S.markedPhase a i j).re
  unfold harmonic51
  linear_combination
    (14*q^3*x^5 + 10*q^2*x^4 + q*(70*x^5 - 125*x^3) + 50*x^4 - 35*x^2)/1024 *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem harmonic42_phase (i j : Label) (hi : i ≠ a) (hj : j ≠ a) (hne : i ≠ j) :
    harmonic42 (S.markedPhase a i j).re =
    ((7:ℂ)*S.Z a i j^4*(star (S.Z a i j))^2 - 8*S.Z a i j^3*(star (S.Z a i j))^1 +
      2*S.Z a i j^2*(star (S.Z a i j))^0).re := by
  obtain ⟨hx,hn⟩ := inverse_phase _ _ (S.Z_phase a i j hi hj hne)
    (S.marked_unit a i j hi hj hne.symm)
  rw [kernel42, re_square, hx, hn]
  let q := Real.sqrt 5
  let x := (S.markedPhase a i j).re
  unfold harmonic42
  linear_combination
    -(7*q^2*x^4 + 15*q*x^3 + 35*x^4 - 37*x^2)/512 *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private theorem full_sum (F : ℂ → ℂ) (f : ℝ → ℝ) (zero : F 0 = 0) (one : F 1 = 1)
    (phase : ∀ i j, i ≠ a → j ≠ a → i ≠ j → f (S.markedPhase a i j).re = (F (S.Z a i j)).re) :
    (∑ i, ∑ j, F (S.Z a i j)).re = S.markedSum a f + 15 := by
  have row (i : Label) (hi : i ∈ univ.erase a) :
      (∑ j, (F (S.Z a i j)).re) =
        (∑ j ∈ (univ.erase a).erase i, f (S.markedPhase a i j).re) + 1 := by
    have hi' := (mem_erase.mp hi).1
    rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ _ hi,
      S.Z_last, zero, Complex.zero_re, add_zero, S.Z_diag, if_neg hi', one, Complex.one_re]
    congr 1
    exact sum_congr rfl fun j hj =>
      (phase i j hi' (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1.symm).symm
  have h : (∑ i, ∑ j, (F (S.Z a i j)).re) = S.markedSum a f + 15 := by
    rw [← sum_erase_add _ _ (mem_univ a), sum_congr rfl row, sum_add_distrib, sum_const,
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [S.Z_first, zero, markedSum]
  simpa only [← Complex.coe_reAddGroupHom, map_sum] using h

theorem harmonic51_sum :
    (∑ i, ∑ j, ((7/2:ℂ)*S.Z a i j^5*(star (S.Z a i j))^1 -
      (5/2)*S.Z a i j^4*(star (S.Z a i j))^0)).re = S.markedSum a harmonic51 + 15 :=
  S.full_sum a (fun z => (7/2:ℂ)*z^5*(star z)^1 - (5/2)*z^4*(star z)^0)
    harmonic51 (by norm_num) (by norm_num) (S.harmonic51_phase a)

theorem harmonic42_sum :
    (∑ i, ∑ j, ((7:ℂ)*S.Z a i j^4*(star (S.Z a i j))^2 - 8*S.Z a i j^3*(star (S.Z a i j))^1 +
      2*S.Z a i j^2*(star (S.Z a i j))^0)).re = S.markedSum a harmonic42 + 15 :=
  S.full_sum a (fun z => (7:ℂ)*z^4*(star z)^2 - 8*z^3*(star z)^1 + 2*z^2*(star z)^0)
    harmonic42 (by norm_num) (by norm_num) (S.harmonic42_phase a)

/-- Lower bound obtained by testing the two projected spherical harmonics. -/
theorem J_lower : -10287/80 + 3*Real.sqrt 5/5 < S.J a := by
  have h := S.harmonic51_nonneg a
  have k := S.harmonic42_nonneg a
  rw [S.harmonic51_sum] at h
  rw [S.harmonic42_sum] at k
  apply S.J_lower_of_harmonics a <;> linarith

end Sic4.SIC
