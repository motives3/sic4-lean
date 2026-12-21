import Sic4.Marked
import Mathlib.Tactic.Linarith

/-! A conditional lower bound for J. The scalar positivity certificate uses
four Bernstein expansions, with rational endpoints and coefficients in ℚ(√5).
The two spherical harmonic inequalities remain explicit hypotheses. -/

noncomputable section
namespace Sic4

def harmonic51 (x : ℝ) : ℝ :=
  let q := Real.sqrt 5
  (-350*q*x^5 - 250*x^4 + 625*q*x^3 + 175*x^2 - 259*q*x + 19)/1024

def harmonic42 (x : ℝ) : ℝ :=
  let q := Real.sqrt 5
  (175*x^4 + 75*q*x^3 - 185*x^2 - 43*q*x + 2)/512

def harmonicResidual (x : ℝ) : ℝ :=
  4*x^3 - 3*x - (25/16)*harmonic51 x - (33/5)*harmonic42 x +
    19/100 - x/50 - 3*x^2/8

namespace Bernstein

private def form (u v a b c d e f : ℝ) : ℝ :=
  a*v^5 + b*u*v^4 + c*u^2*v^3 + d*u^3*v^2 + e*u^4*v + f*u^5

private theorem positive {u v a b c d e f : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    0 < form u v a b c d e f := by
  unfold form
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [zero_add] at huv
    positivity
  · positivity

private theorem sqrt_bounds :
    223606/100000 < Real.sqrt 5 ∧ Real.sqrt 5 < 223607/100000 := by
  have hn := Real.sqrt_nonneg 5
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  constructor
  · nlinarith
  · nlinarith

private theorem first (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1/3) : 0 < harmonicResidual x := by
  let q := Real.sqrt 5
  have h : 52428800 * harmonicResidual x =
      form (x+1) (1-3*x) (22370*q - 49993) (1910884 - 103055*q)
        (9814228 - 2905210*q) (9317406 - 3335020*q) (3240760*q - 7025083)
        (3080155*q - 6877650) := by
    unfold harmonicResidual harmonic51 harmonic42 q form
    ring
  apply (mul_pos_iff_of_pos_left (show (0:ℝ) < 52428800 by norm_num)).mp
  rw [h]
  obtain ⟨h1,h2⟩ := sqrt_bounds
  unfold q
  apply positive <;> linarith only [hl,hr,h1,h2]

private theorem second (x : ℝ) (hl : 1/3 ≤ x) (hr : x ≤ 2/5) : 0 < harmonicResidual x := by
  let q := Real.sqrt 5
  have h : 409600 * harmonicResidual x =
      form (3*x-1) (2-5*x) (24641240*q - 55021200) (209129330*q - 467385334)
        (707599825*q - 1582014385) (1193127250*q - 2667389225)
        (1002539375*q - 2240425125) (335818750*q - 749976875) := by
    unfold harmonicResidual harmonic51 harmonic42 q form
    ring
  apply (mul_pos_iff_of_pos_left (show (0:ℝ) < 409600 by norm_num)).mp
  rw [h]
  obtain ⟨h1,h2⟩ := sqrt_bounds
  unfold q
  apply positive <;> linarith only [hl,hr,h1,h2]

private theorem third (x : ℝ) (hl : 2/5 ≤ x) (hr : x ≤ 9/10) : 0 < harmonicResidual x := by
  let q := Real.sqrt 5
  have h : 6400000000 * harmonicResidual x =
      form (5*x-2) (9-10*x) (537310*q - 1199963) (5569775*q - 12379850)
        (19046050*q - 41325955) (21403375*q - 44786370)
        (12769070 - 5503600*q) (33754764 - 15081030*q) := by
    unfold harmonicResidual harmonic51 harmonic42 q form
    ring
  apply (mul_pos_iff_of_pos_left (show (0:ℝ) < 6400000000 by norm_num)).mp
  rw [h]
  obtain ⟨h1,h2⟩ := sqrt_bounds
  unfold q
  apply positive <;> linarith only [hl,hr,h1,h2]

private theorem fourth (x : ℝ) (hl : 9/10 ≤ x) (hr : x ≤ 1) : 0 < harmonicResidual x := by
  let q := Real.sqrt 5
  have h : 409600 * harmonicResidual x =
      form (10*x-9) (1-x) (21096727500 - 9425643750*q) (12338809750 - 5517796250*q)
        (2839913550 - 1269846125*q) (322500205 - 144043975*q)
        (18108742 - 8070790*q) (402872 - 178960*q) := by
    unfold harmonicResidual harmonic51 harmonic42 q form
    ring
  apply (mul_pos_iff_of_pos_left (show (0:ℝ) < 409600 by norm_num)).mp
  rw [h]
  obtain ⟨h1,h2⟩ := sqrt_bounds
  unfold q
  apply positive <;> linarith only [hl,hr,h1,h2]

end Bernstein

theorem harmonicResidual_pos (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) :
    0 < harmonicResidual x := by
  rcases le_total x (1/3) with h1 | h1
  · exact Bernstein.first x hl h1
  rcases le_total x (2/5) with h2 | h2
  · exact Bernstein.second x h1 h2
  rcases le_total x (9/10) with h3 | h3
  · exact Bernstein.third x h2 h3
  exact Bernstein.fourth x h3 hr

namespace SIC
open Finset

variable (S : SIC) (a : Label)

/-- Sum over the 210 ordered pairs outside the mark. -/
def markedSum (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ univ.erase a, ∑ j ∈ (univ.erase a).erase i, f (S.markedPhase a i j).re

private theorem row_count (i : Label) (hi : i ≠ a) :
    ((univ.erase a).erase i).card = 14 := by
  rw [card_erase_of_mem (by simp [hi]), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]

private theorem residual_sum_pos : 0 < S.markedSum a harmonicResidual := by
  have hc : (univ.erase a).card = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  unfold markedSum
  refine sum_pos (fun i hi => ?_) (card_pos.mp (by omega))
  have hi' := (mem_erase.mp hi).1
  refine sum_pos (fun j hj => ?_) (card_pos.mp (by rw [row_count a i hi']; decide))
  have hu := S.marked_unit a i j hi' (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
  rw [Complex.normSq_apply] at hu
  apply harmonicResidual_pos <;> nlinarith [sq_nonneg (S.markedPhase a i j).im]

private def cubic (x : ℝ) : ℝ := 4*x^3 - 3*x

private theorem residual_sum :
    S.markedSum a harmonicResidual = S.J a - (25/16)*S.markedSum a harmonic51 -
      (33/5)*S.markedSum a harmonic42 + 15*(14*(19/100) - 2*Real.sqrt 5/50 - 3*6/8) := by
  let row (f : ℝ → ℝ) (i : Label) :=
    ∑ j ∈ (univ.erase a).erase i, f (S.markedPhase a i j).re
  have term (x : ℝ) : harmonicResidual x = cubic x - (25/16)*harmonic51 x -
      (33/5)*harmonic42 x + 19/100 - x/50 - 3*x^2/8 := rfl
  have row_eq (i : Label) (hi : i ∈ univ.erase a) :
      row harmonicResidual i =
        row cubic i - (25/16)*row harmonic51 i - (33/5)*row harmonic42 i +
          (14*(19/100) - 2*Real.sqrt 5/50 - 3*6/8) := by
    have hi' := (mem_erase.mp hi).1
    unfold row
    simp only [term, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div, sum_const,
      nsmul_eq_mul, row_count a i hi', S.marked_row a i hi', S.marked_row_sq a i hi']
    norm_num
    ring
  have hc : (univ.erase a).card = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  change (∑ i ∈ univ.erase a, row harmonicResidual i) = _
  rw [sum_congr rfl row_eq, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat, S.J_cubic]
  rfl

/-- The two off-diagonal harmonic estimates are inputs. This theorem only
uses their scalar sums, the unit moduli, and the two row moments. -/
theorem J_lower_of_harmonics
    (h51 : -15 ≤ S.markedSum a harmonic51)
    (h42 : -15 ≤ S.markedSum a harmonic42) :
    -10287/80 + 3*Real.sqrt 5/5 < S.J a := by
  have h := S.residual_sum_pos a
  rw [S.residual_sum] at h
  linarith

end SIC
end Sic4
