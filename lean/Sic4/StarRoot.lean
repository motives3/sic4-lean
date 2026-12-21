import Sic4.StarRelax
import Sic4.StarTest

/-! Recover the positive root from a row of unscaled real triple products. -/

noncomputable section
namespace Sic4.Link
open Finset

def raw (S : SIC) (a b k : Label) : ℝ :=
  5 * (Flow.g S a b * Flow.g S b k * Flow.g S k a).re

def offset (S : SIC) (a b : Label) : ℝ :=
  7 - 5 * ∑ k ∈ away a b, (raw S a b k)^3

def rootValue (S : SIC) (a : Label) : ℝ :=
  (5/162) * ((∑ b ∈ univ.erase a, offset S a b) - 9)

theorem scaled_raw (S : SIC) (a b k : Label) :
    x S a b k = Real.sqrt 5 * raw S a b k := by
  unfold x phase raw
  norm_num [Complex.mul_re, Complex.mul_im]
  ring

theorem scaled_weight (S : SIC) (a b : Label) :
    weight S a b = Real.sqrt 5 * offset S a b - 12 := by
  have cube : (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
    rw [pow_succ,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  simp only [weight,cubic,scaled_raw,mul_pow,← mul_sum,cube,offset]
  ring

theorem root_pos (S : SIC) (a : Label) : 0 < rootValue S a := by
  have lower (b : Label) (hb : b ∈ univ.erase a) : 3 ≤ offset S a b := by
    have e := physical_bound S a b (mem_erase.mp hb).1.symm
    rw [scaled_weight] at e
    have hi : Real.sqrt 5 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
    linarith
  have total := sum_le_sum lower
  rw [sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [show (((16 : ℕ) - 1 : ℕ) : ℝ) = 15 by norm_num] at total
  unfold rootValue
  linarith

theorem root_standard {S : SIC} (h : S.IsStandard) (a : Label) :
    rootValue S a = Real.sqrt 5 := by
  have e := row_identity h a
  simp only [scaled_weight,sum_sub_distrib,← mul_sum,sum_const,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin,nsmul_eq_mul,total] at e
  rw [show (((16 : ℕ) - 1 : ℕ) : ℝ) = 15 by norm_num] at e
  unfold rootValue
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  linear_combination 5/162 * e - Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

end Sic4.Link
