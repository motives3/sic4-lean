import Sic4.HarmonicBridge
import Sic4.MarkedEnergy

/-! A trace inequality from the (4,2) spherical harmonic. The projected
off-diagonal entries lie on a circle, so the real kernel becomes a
combination of ordinary Gram powers. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

private def harmonicGap (z : ℂ) : ℂ :=
  64 * (7*z^4*(star z)^2 - 8*z^3*(star z)^1 + 2*z^2*(star z)^0) -
    28*z^4 - 58*z^3 - 31*z^2 - 13*z

private theorem harmonicGap_re (z : ℂ) (h : Complex.normSq (1 + 4*z) = 5) :
    (harmonicGap z).re = -1 := by
  rw [Complex.normSq_apply] at h
  norm_num [Complex.mul_re, Complex.mul_im] at h
  have hn : 4*(z.re^2 + z.im^2) + 2*z.re = 1 := by linear_combination h / 4
  norm_num [harmonicGap, Complex.mul_re, Complex.mul_im, Complex.star_def, pow_succ]
  linear_combination
    (112*z.re^4 - 56*z.re^3 - 79*z.re^2 + 56*z.re*z.im^2 + 11*z.re -
      112*z.im^4 + 93*z.im^2 - 1) * hn

variable (S : SIC) (a : Label)

private theorem harmonicGap_sum : (∑ i, ∑ j, harmonicGap (S.Z a i j)).re = -1200 := by
  have row (i : Label) (hi : i ∈ univ.erase a) :
      (∑ j, (harmonicGap (S.Z a i j)).re) = -80 := by
    have hc : ((univ.erase a).erase i).card = 14 := by
      rw [card_erase_of_mem hi, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    have entry (j : Label) (hj : j ∈ (univ.erase a).erase i) :
        (harmonicGap (S.Z a i j)).re = -1 := by
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      have hi' := (mem_erase.mp hi).1
      have hj'' := (mem_erase.mp hj').1
      apply harmonicGap_re
      rw [S.Z_phase a i j hi' hj'' hne.symm, map_mul, S.marked_unit a i j hi' hj'' hne,
        Complex.normSq_ofReal, mul_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ _ hi,
      S.Z_last, S.Z_diag, if_neg (mem_erase.mp hi).1, sum_congr rfl entry,
      sum_const, hc]
    norm_num [harmonicGap]
  simp only [← Complex.coe_reAddGroupHom, map_sum]
  simp only [Complex.coe_reAddGroupHom]
  rw [← sum_erase_add _ _ (mem_univ a), sum_congr rfl row, sum_const,
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [S.Z_first, harmonicGap]

theorem square_transpose_trace (Z : LabelMat) :
    (squareProjection Z * (squareProjection Z)ᵀ).trace =
      (4/25 : ℂ) * ∑ i, ∑ j, Z i j ^ 4 := by
  simp only [trace, diag_apply, Matrix.mul_apply, squareProjection, of_apply,
    transpose_apply, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The diagonal contribution of the projected Gram matrix fixes the constant 48. -/
theorem harmonic_trace_bound :
    0 ≤ 7 * (squareProjection (S.Z a) * (squareProjection (S.Z a))ᵀ).trace.re +
      29 * S.angleTrace a - 48 := by
  have h := S.harmonicGap_sum a
  simp only [harmonicGap, sum_sub_distrib, ← mul_sum, S.Z_sum_sq, S.Z_sum, mul_zero,
    sub_zero] at h
  norm_num [Complex.mul_re] at h
  rw [angleTrace, projection_trace, square_transpose_trace]
  norm_num [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_ofNat]
  have hp := S.harmonic42_nonneg a
  norm_num at hp
  linarith only [h, hp]

end Sic4.SIC
