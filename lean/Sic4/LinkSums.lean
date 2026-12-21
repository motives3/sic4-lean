import Sic4.FlowLocal
import Sic4.Marked
import Mathlib.Data.Complex.BigOperators

/-! Real parts of normalized triple products in the link of a marked line. -/
noncomputable section
namespace Sic4.Link

open Finset Sic4.Flow

def phase (S : SIC) (a b c : Label) : ℂ :=
  5 * (Real.sqrt 5 : ℂ) * (g S a b * g S b c * g S c a)

def x (S : SIC) (a b c : Label) : ℝ := (phase S a b c).re

def away (a b : Label) : Finset Label := (univ.erase a).erase b

theorem away_card (a b : Label) (ab : a ≠ b) : (away a b).card = 14 := by
  rw [away, card_erase_of_mem (by simp [ab.symm]), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]

variable (S : SIC)

theorem phase_normSq (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Complex.normSq (phase S a b c) = 1 :=
  S.marked_unit a b c ab.symm ac.symm bc.symm

theorem phase_cyclic (a b c : Label) : phase S a b c = phase S b c a := by
  unfold phase
  ring

theorem phase_reverse (a b c : Label) : star (phase S a b c) = phase S a c b := by
  have r : star (Real.sqrt 5 : ℂ) = Real.sqrt 5 := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [phase, star_mul, Flow.reverse, r, star_ofNat]
  ring

theorem x_cyclic (a b c : Label) : x S a b c = x S b c a :=
  congrArg Complex.re (phase_cyclic S a b c)

theorem x_swap (a b c : Label) : x S a b c = x S a c b := by
  rw [x, x, ← phase_reverse, Complex.star_def, Complex.conj_re]

theorem x_swap_left (a b c : Label) : x S a b c = x S b a c :=
  (x_cyclic S a b c).trans (x_swap S b c a)

theorem sum_x (a b : Label) (ab : a ≠ b) :
    (∑ k ∈ away a b, x S a b k) = 2 * Real.sqrt 5 :=
  S.marked_row a b ab.symm

theorem sum_x_sq (a b : Label) (ab : a ≠ b) :
    (∑ k ∈ away a b, (x S a b k)^2) = 6 :=
  S.marked_row_sq a b ab.symm

private theorem edge (a b : Label) (ab : a ≠ b) : g S a b * g S b a = 1/5 := by
  rw [digon,if_neg ab,mul_zero,add_zero]

theorem x_self (a b : Label) (ab : a ≠ b) : x S a b b = Real.sqrt 5 := by
  rw [x,phase,diag,mul_one,edge S a b ab]
  have h : 5 * (Real.sqrt 5 : ℂ) * (1/5) = (Real.sqrt 5 : ℂ) := by ring
  rw [h,Complex.ofReal_re]

private theorem mixed (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) :
    (∑ k, (phase S a b k * phase S a c k + phase S a b k * star (phase S a c k))) =
      12 + 4*(Real.sqrt 5 : ℂ)*phase S a b c := by
  have sq5 : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have scalar : (5 * (Real.sqrt 5 : ℂ))^2 = 125 := by
    rw [mul_pow, sq5]
    norm_num
  have cross : 4*(Real.sqrt 5 : ℂ)*phase S a b c =
      100*(g S a b * g S b c * g S c a) := by
    unfold phase
    linear_combination 20 * (g S a b * g S b c * g S c a) * sq5
  simp only [sum_add_distrib, phase_reverse]
  calc
    _ = (5 * (Real.sqrt 5 : ℂ))^2 * g S a b * g S a c *
          (∑ k, (g S b k * g S k a) * (g S c k * g S k a)) +
        (5 * (Real.sqrt 5 : ℂ))^2 * g S a b * g S c a *
          (∑ k, (g S b k * g S k a) * (g S a k * g S k c)) := by
      simp only [phase, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
    _ = 300*(g S a b * g S b a)*(g S a c * g S c a) +
        100*(g S a b * g S b c * g S c a) := by
      rw [scalar, two_paths, two_paths, diag]
      ring
    _ = _ := by
      rw [edge S a b ab, edge S a c ac, cross]
      ring

/-- The diagonal and endpoint contributions are included here. -/
theorem sum_x_mul_all (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) :
    (∑ k, x S a b k * x S a c k) = 6 + 2 * Real.sqrt 5 * x S a b c := by
  have term (u v : ℂ) : (u*v + u*star v).re = 2*(u.re*v.re) := by
    rw [Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.star_def,
      Complex.conj_im,Complex.conj_re]
    ring
  have h := congrArg Complex.re (mixed S a b c ab ac)
  simp only [Complex.re_sum,term,← mul_sum] at h
  norm_num [Complex.mul_re,Complex.mul_im] at h
  unfold x
  linear_combination h / 2

theorem sum_x_mul (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∑ k ∈ (away a b).erase c, x S a b k * x S a c k) = 1 := by
  let f (k : Label) := x S a b k * x S a c k
  have hb : b ∈ univ.erase a := by simp [ab.symm]
  have hc : c ∈ away a b := by simp [away,ac.symm,bc.symm]
  have total : (∑ k ∈ (away a b).erase c, f k) + f c + f b + f a =
      6 + 2 * Real.sqrt 5 * x S a b c := by
    rw [sum_erase_add _ f hc, away, sum_erase_add _ f hb, sum_erase_add _ f (mem_univ a)]
    exact sum_x_mul_all S a b c ab ac
  have end_a (d : Label) (ad : a ≠ d) : x S a d a = Real.sqrt 5 :=
    (x_cyclic S a d a).trans (x_self S d a ad.symm)
  simp only [f,x_self S a b ab,x_self S a c ac,end_a b ab,end_a c ac,x_swap S a c b] at total
  linear_combination total - Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

end Sic4.Link
