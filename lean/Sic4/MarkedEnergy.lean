import Sic4.Projected
import Sic4.ProjectionEnergy

/-! The projected third moment of an arbitrary marked SIC. -/

noncomputable section
namespace Sic4.SIC
open Finset Matrix

variable (S : SIC)

def angleTrace (a : Label) : ℝ :=
  (squareProjection (S.Z a) * linearBar (S.Z a)).trace.re

theorem angleTrace_range (a : Label) : 0 ≤ S.angleTrace a ∧ S.angleTrace a ≤ 3 := by
  have ht : (S.Z a).trace = 15 := by
    unfold Matrix.trace
    rw [← sum_erase_add _ _ (mem_univ a)]
    have hh (i : Label) (hi : i ∈ univ.erase a) : (S.Z a).diag i = 1 :=
      (S.Z_diag a i).trans (if_neg (mem_erase.mp hi).1)
    rw [sum_congr rfl hh, Matrix.diag_apply, S.Z_diag a a, if_pos rfl,
      sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
    norm_num
  exact (projection_energy _ (S.Z_hermitian a) ht (S.Z_square a) (S.Z_tensor a)).2.2.2.2.2

private theorem gram_cube (a i : Label) (hi : i ≠ a) :
    64 * (∑ j, (S.Z a i j)^3) =
    5 * (Real.sqrt 5 : ℂ) * (∑ j ∈ (univ.erase a).erase i, S.markedPhase a i j^3) + 110 := by
  let q := (Real.sqrt 5 : ℂ)
  have hq : q^2 = 5 := by
    unfold q
    exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  have step (j : Label) (hj : j ∈ (univ.erase a).erase i) :
      64 * (S.Z a i j)^3 =
      5*q*S.markedPhase a i j^3 - 15*S.markedPhase a i j^2 + 3*q*S.markedPhase a i j - 1 := by
    have e : 1+4*S.Z a i j = q * S.markedPhase a i j :=
      S.Z_phase a i j hi (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1.symm
    calc
      _ = (q*S.markedPhase a i j - 1)^3 := by rw [← e]; ring
      _ = _ := by
        linear_combination (q*S.markedPhase a i j^3-3*S.markedPhase a i j^2)*hq
  have row := sum_congr (s₁ := (univ.erase a).erase i) rfl step
  have hc : ((univ.erase a).erase i).card = 14 := by
    rw [card_erase_of_mem (by simp [hi]),card_erase_of_mem (mem_univ a),card_univ,
      Fintype.card_fin]
  rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add (univ.erase a) _
    (show i ∈ univ.erase a by simp [hi]), S.Z_last, S.Z_diag, if_neg hi]
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, hc, nsmul_eq_mul,
    S.marked_phase_sums a i hi] at row
  push_cast at row
  dsimp only [q] at row hq
  linear_combination row + 6*hq

theorem marked_energy (a : Label) :
    64 * (∑ i, ∑ j, (S.Z a i j)^3).re = 5 * Real.sqrt 5 * S.J a + 1650 := by
  have h := sum_congr (s₁ := univ.erase a) rfl
    (fun i hi => S.gram_cube a i (mem_erase.mp hi).1)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ a),
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [show ((16 - 1 : ℕ) : ℂ) * 110 = 1650 by norm_num] at h
  rw [← sum_erase_add _ _ (mem_univ a)]
  simp only [S.Z_first,zero_pow (by decide : 3 ≠ 0), sum_const_zero, add_zero]
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    show (64:ℂ).re=64 by norm_num, show (64:ℂ).im=0 by norm_num,
    show (5:ℂ).re=5 by norm_num, show (5:ℂ).im=0 by norm_num,
    show (1650:ℂ).re=1650 by norm_num, Complex.add_re, mul_zero, zero_mul, add_zero,
    sub_zero] at hr
  unfold J
  simp only [← Complex.coe_reAddGroupHom,map_sum] at hr ⊢
  linarith

theorem J_trace (a : Label) :
    S.J a = Real.sqrt 5 * (32 * S.angleTrace a - 66) := by
  have h := S.marked_energy a
  have hq := Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  rw [angleTrace,projection_trace]
  norm_num [Complex.mul_re,Complex.div_re,Complex.div_im,Complex.normSq_ofNat]
  linear_combination -(Real.sqrt 5)/25*h - (S.J a)/5*hq

theorem J_bounds (a : Label) : -66 * Real.sqrt 5 ≤ S.J a ∧ S.J a ≤ 30 * Real.sqrt 5 := by
  have b := S.angleTrace_range a
  rw [S.J_trace a]
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

end Sic4.SIC
