import Sic4.FlipSize

/-! Rigidity of a flat eigenvector on at most five labels.
Subtracting its rank-one matrix leaves a zero diagonal and bounds
the sum of the absolute values in each row by three. On the orthogonal
complement a second eigenvector would have eigenvalue four. -/

namespace Sic4.SIC
open Finset

variable (S : SIC)

private theorem flat_row_bound (B : Finset Label) (size : B.card ≤ 5)
    (g : Label → ℂ) (flat : ∀ i ∈ B, Complex.normSq (g i) = 1)
    (eg : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * g j = 3 * g i)
    (i : Label) (hi : i ∈ B) :
    ∑ j ∈ B.erase i, ‖5 * S.signGram i j ^ 2 - g i * star (g j)‖ ≤ 3 := by
  let A (j : Label) := 5 * S.signGram i j ^ 2
  let D (j : Label) := A j - g i * star (g j)
  have sq (j : Label) (hj : j ∈ B.erase i) :
      ‖D j‖ ^ 2 = 2 - 2 * (A j * g j * star (g i)).re := by
    have angle : Complex.normSq (S.signGram i j) = 1/5 :=
      S.angle i j (mem_erase.mp hj).1.symm
    have unit : Complex.normSq (A j) = 1 := by
      unfold A
      rw [map_mul, map_pow, angle, Complex.normSq_ofNat]
      norm_num
    have adj : Complex.normSq (g i * star (g j)) = 1 := by
      rw [map_mul, Complex.star_def, Complex.normSq_conj, flat i hi,
        flat j (mem_erase.mp hj).2, one_mul]
    rw [← Complex.normSq_eq_norm_sq, show D j = A j - g i * star (g j) from rfl,
      Complex.normSq_sub, unit, adj, ← Complex.star_def, star_mul, star_star, ← mul_assoc,
      one_add_one_eq_two]
  have re : (∑ j ∈ B.erase i, (A j * g j * star (g i)).re) = 3 := by
    have e : ∑ j ∈ B.erase i, A j * g j = 3 * g i := eg i hi
    rw [← Complex.coe_reAddGroupHom, ← map_sum, ← sum_mul, e, mul_assoc,
      Complex.star_def, Complex.mul_conj, flat i hi]
    norm_num
  have point (j : Label) (hj : j ∈ B.erase i) :
      2 * ‖D j‖ ≤ 3 - 2 * (A j * g j * star (g i)).re := by
    nlinarith [sq_nonneg (‖D j‖ - 1), sq j hj]
  have bound := sum_le_sum point
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, re] at bound
  have n : ((B.erase i).card : ℝ) ≤ 4 := by
    exact_mod_cast (show (B.erase i).card ≤ 4 by rw [card_erase_of_mem hi]; omega)
  change ∑ j ∈ B.erase i, ‖D j‖ ≤ 3
  linarith

/-- A flat eigenvector spans the entire eigenspace at eigenvalue three
on any set of at most five labels. -/
theorem flip_flat_span (B : Finset Label) (size : B.card ≤ 5) (f g : Label → ℂ)
    (flat' : ∀ i ∈ B, Complex.normSq (g i) = 1)
    (ef : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i)
    (eg : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * g j = 3 * g i) :
    ∃ t : ℂ, ∀ i ∈ B, f i = t * g i := by
  rcases B.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, by simp⟩
  have nz : (B.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  let t := (∑ j ∈ B, star (g j) * f j) / B.card
  let u (j : Label) := f j - t * g j
  have unit (j : Label) (hj : j ∈ B) : star (g j) * g j = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, flat' j hj, Complex.ofReal_one]
  have orth : ∑ j ∈ B, star (g j) * u j = 0 := by
    have term (j : Label) (hj : j ∈ B) :
        star (g j) * u j = star (g j) * f j - t := by
      rw [show u j = f j - t * g j from rfl, mul_sub, mul_left_comm _ t, unit j hj, mul_one]
    rw [sum_congr rfl term, sum_sub_distrib, sum_const, nsmul_eq_mul,
      show (B.card : ℂ) * t = _ from mul_div_cancel₀ _ nz, sub_self]
  obtain ⟨i, hi, top⟩ := exists_max_image B (fun j => ‖u j‖) ne
  let A (j : Label) := 5 * S.signGram i j ^ 2
  let D (j : Label) := A j - g i * star (g j)
  have eig : ∑ j ∈ B.erase i, A j * u j = 3 * u i := by
    simp only [A, u, mul_sub, sum_sub_distrib, mul_left_comm _ t, ← mul_sum,
      ef i hi, eg i hi]
  have cut : ∑ j ∈ B.erase i, (g i * star (g j)) * u j = -u i := by
    have all := sum_erase_add B (fun j => star (g j) * u j) hi
    rw [orth] at all
    simp only [mul_assoc, ← mul_sum, eq_neg_of_add_eq_zero_left all, mul_neg]
    rw [← mul_assoc, mul_comm (g i), unit i hi, one_mul]
  have residual : ∑ j ∈ B.erase i, D j * u j = 4 * u i := by
    simp only [D, sub_mul, sum_sub_distrib, eig, cut]
    ring
  have bound : 4 * ‖u i‖ ≤ 3 * ‖u i‖ := by
    calc
      _ = ‖(4 : ℂ) * u i‖ := by rw [norm_mul]; norm_num
      _ = ‖∑ j ∈ B.erase i, D j * u j‖ := by rw [residual]
      _ ≤ ∑ j ∈ B.erase i, ‖D j * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ B.erase i, ‖D j‖ * ‖u i‖ := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (top j (mem_erase.mp hj).2) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (S.flat_row_bound B size g flat' eg i hi) (norm_nonneg _)
  refine ⟨t, fun j hj => sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  change ‖u j‖ = 0
  linarith [top j hj, norm_nonneg (u j)]

/-- Two flat eigenvectors of the phase squares with eigenvalue three
are proportional on any set of at most five labels. -/
theorem flip_flat (B : Finset Label) (size : B.card ≤ 5) (f g : Label → ℂ)
    (flat : ∀ i ∈ B, Complex.normSq (f i) = 1)
    (flat' : ∀ i ∈ B, Complex.normSq (g i) = 1)
    (ef : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i)
    (eg : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * g j = 3 * g i) :
    ∃ t : ℂ, ∀ i ∈ B, f i = t * g i := by
  obtain ⟨t, ht⟩ := S.flip_flat_span B size g f flat eg ef
  refine ⟨t⁻¹, fun i hi => ?_⟩
  have nz : t ≠ 0 := by
    intro z
    have eq := flat' i hi
    rw [ht i hi, z, zero_mul, map_zero] at eq
    exact zero_ne_one eq
  rw [ht i hi, inv_mul_cancel_left₀ nz]

end Sic4.SIC
