import Sic4.SignRows

/-! Gershgorin's bound on the support of a polarized sign difference.
For a four-element support, equality in the bound fixes the moduli. -/

namespace Sic4.SIC
open Finset

variable (S : SIC)

/-- Every nonzero eigenvector with eigenvalue three for the off-diagonal
phase squares requires at least four labels. With exactly four, a single
rescaling gives modulus one at each label. -/
theorem flip_size (B : Finset Label) (f : Label → ℂ) (live : ∃ i ∈ B, f i ≠ 0)
    (eig : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i) :
    4 ≤ B.card ∧ (B.card = 4 → ∃ z : ℂ, z ≠ 0 ∧ ∀ i ∈ B, Complex.normSq (z * f i) = 1) := by
  obtain ⟨k, hk, nk⟩ := live
  obtain ⟨i, hi, top⟩ := exists_max_image B (fun j => ‖f j‖) ⟨k, hk⟩
  have pos : 0 < ‖f i‖ := (norm_pos_iff.mpr nk).trans_le (top k hk)
  have low : 3 * ‖f i‖ ≤ ∑ j ∈ B.erase i, ‖f j‖ := by
    calc
      _ = ‖(3 : ℂ) * f i‖ := by rw [norm_mul]; norm_num
      _ = ‖∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j‖ := by rw [eig i hi]
      _ ≤ ∑ j ∈ B.erase i, ‖5 * S.signGram i j ^ 2 * f j‖ := norm_sum_le _ _
      _ = _ := by
        refine sum_congr rfl fun j hj => ?_
        have ij : i ≠ j := (mem_erase.mp hj).1.symm
        rw [norm_mul, norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq,
          signGram, Matrix.of_apply, S.angle i j ij]
        norm_num
  have upper (j : Label) (hj : j ∈ B.erase i) : ‖f j‖ ≤ ‖f i‖ :=
    top j (mem_erase.mp hj).2
  have cap := sum_le_sum upper
  constructor
  · have le := low.trans cap
    rw [sum_const, nsmul_eq_mul] at le
    have size : 3 ≤ (B.erase i).card := by
      exact_mod_cast (le_of_mul_le_mul_right le pos)
    rw [card_erase_of_mem hi] at size
    omega
  · intro four
    have eq : (∑ j ∈ B.erase i, ‖f j‖) = ∑ _j ∈ B.erase i, ‖f i‖ := by
      apply le_antisymm cap
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, four]
      norm_num
      exact low
    refine ⟨(f i)⁻¹, inv_ne_zero (norm_pos_iff.mp pos), fun j hj => ?_⟩
    have same : ‖f j‖ = ‖f i‖ := by
      by_cases ji : j = i
      · rw [ji]
      exact (sum_eq_sum_iff_of_le upper).mp eq j (mem_erase.mpr ⟨ji, hj⟩)
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_inv, same,
      inv_mul_cancel₀ pos.ne', one_pow]

end Sic4.SIC
