import Sic4.Character
import Sic4.FifthProfile
import Sic4.FifthSpectrum

/-! A mixed second moment rules out the profile constraints simultaneously. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC)

/-- For orthogonal trace-one idempotents A and B the centered coordinates give
a mixed sum of -8. Only the zero product and the traces are used. -/
theorem mixed_profile_sum (A B : Mat) (hA : A.trace = 1) (hB : B.trace = 1) (ab : A * B = 0) :
    (∑ i, (5 * (A * S.P i).trace - 1) * (5 * (B * S.P i).trace - 1 - 1)) = -8 := by
  have sm := S.second_moment A B
  rw [ab, trace_zero, hA, hB] at sm
  have h (i : Label) : (5 * (A * S.P i).trace - 1) * (5 * (B * S.P i).trace - 1 - 1) =
      25 * ((A * S.P i).trace * (B * S.P i).trace) -
        10 * (A * S.P i).trace - 5 * (B * S.P i).trace + 2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, S.sum_tr,
    hA, hB, sum_const, card_univ, nsmul_eq_mul, Label, Fintype.card_fin]
  push_cast
  linear_combination 5 * sm

/-- Each column is a character sum in the spectral coordinates. -/
theorem profile_transform (W : Mat) {z : ℂ} (hz : z^5 = 1) (hn : z ≠ 1)
    (i : Label) (t : ℕ) (ht : 0 < t) (ht' : t < 5) :
    fifthDFT z (fun j => 5 * (fifthProj W z j * S.P i).trace - 1) t =
      5 * (W^(5-t) * S.P i).trace := by
  have he := fifthProj_inv W hz hn (k := 5-t) (by omega)
  rw [show 5-(5-t)=t by omega] at he
  rw [← he, Finset.sum_mul, trace_sum, Finset.mul_sum, fifthDFT]
  have sub (j : ℕ) :
      z^(j*t) * (5 * (fifthProj W z j * S.P i).trace - 1) =
      5 * ((z^(t*j) • fifthProj W z j) * S.P i).trace - z^(t*j) := by
    rw [Nat.mul_comm j t, smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  simp only [sub, sum_sub_distrib, fifthGeom hz hn t, if_neg (Nat.not_dvd_of_pos_of_lt ht ht'),
    sub_zero]

theorem fifth_incompatible (W : Mat) (a : Label) (z : ℂ) (hz : z ^ 5 = 1) (hn : z ≠ 1)
    (per : W ^ 5 = 1) (h0 : fifthProj W z 0 = S.P a) (h1 : fifthProj W z 1 = 0)
    (h2 : (fifthProj W z 2).trace = 1) (h3 : (fifthProj W z 3).trace = 1)
    (move : ∀ i, i ≠ a → ∀ t : ℕ, 0 < t → t < 5 →
      (W^t * S.P i).trace * (W^(5-t) * S.P i).trace = 1/5) : False := by
  let x (i : Label) (j : ℕ) := 5 * (fifthProj W z j * S.P i).trace - 1
  have each (i : Label) : x i 2 * (x i 3 - 1) = if i = a then 2 else 0 := by
    split
    · subst i
      have off (j : ℕ) (hj : j < 5) (hj0 : j ≠ 0) : x a j = -1 := by
        unfold x
        rw [← h0, fifthProj_mul per hz hn hj (by decide : 0 < 5), if_neg hj0]
        simp
      rw [off 2 (by decide) (by decide), off 3 (by decide) (by decide)]
      norm_num
    · rename_i hi
      apply fifth_profile z hz hn (x i)
      · unfold x
        rw [h0, S.tr_pair, if_neg (Ne.symm hi)]
        norm_num
      · simp [x, h1]
      · unfold x
        rw [sum_sub_distrib, ← Finset.mul_sum, ← trace_sum, ← Finset.sum_mul,
          fifthProj_sum W hz hn, one_mul, S.tr_P]
        norm_num
      · unfold x
        rw [S.profile_transform W hz hn i 1 (by decide) (by decide),
          S.profile_transform W hz hn i 4 (by decide) (by decide)]
        change 5 * (W^4 * S.P i).trace * (5 * (W^1 * S.P i).trace) = 5
        linear_combination 25 * move i hi 1 (by decide) (by decide)
      · unfold x
        rw [S.profile_transform W hz hn i 2 (by decide) (by decide),
          S.profile_transform W hz hn i 3 (by decide) (by decide)]
        change 5 * (W^3 * S.P i).trace * (5 * (W^2 * S.P i).trace) = 5
        linear_combination 25 * move i hi 2 (by decide) (by decide)
  have he : (∑ i, x i 2 * (x i 3 - 1)) = -8 :=
    S.mixed_profile_sum _ _ h2 h3 (by
      rw [fifthProj_mul per hz hn (by decide : 2 < 5) (by decide : 3 < 5), if_neg (by decide)])
  simp only [each, sum_ite_eq', mem_univ, if_true] at he
  norm_num at he

end Sic4.SIC
