import Sic4.Projected

/-! Vanishing projected moments. The bilinear and mixed cubic relations
come from a single polarized moment with one leg at the mark. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC)

private theorem radical_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)

private theorem mark_reverse (a k : Label) (hk : k ≠ a) :
    overlap ((S.dephaseAt a).v k) ((S.dephaseAt a).v a) = (Real.sqrt 5 : ℂ)/5 := by
  rw [overlap, Matrix.star_dotProduct]
  change star (overlap _ _) = _
  rw [S.dephase_row _ _ hk]
  simp [Complex.star_def]

theorem Z_sum (a i : Label) : (∑ k, S.Z a i k) = 0 := by
  let T := S.dephaseAt a
  have term (k : Label) : S.Z a i k =
      (5/2 : ℂ) * (overlap (S.y a i) (T.v k) * overlap (T.v k) (T.v a)) := by
    by_cases h : k = a
    · rw [h, S.Z_last, S.y_orthogonal', zero_mul, mul_zero]
    rw [S.Z_right, S.mark_reverse a k h]
    unfold T
    ring
  rw [sum_congr rfl (fun k _ => term k), ← mul_sum, T.first_moment,
    S.y_orthogonal', mul_zero, mul_zero]

private theorem dyad_pair (x z : Vec) (k : Label) :
    (vecMulVec z (star x) * S.P k).trace = overlap x (S.v k) * overlap (S.v k) z := by
  unfold P overlap
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm z]

theorem Z_polarized (a i j : Label) (z : Vec) :
    (∑ k, S.Z a i k * S.Z a j k * overlap ((S.dephaseAt a).v k) z) = 0 := by
  let T := S.dephaseAt a
  let A := vecMulVec (T.v a) (star (S.y a i))
  let B := vecMulVec z (star (S.y a j))
  have ta : A.trace = 0 := by
    unfold A
    rw [trace_vecMulVec, dotProduct_comm]
    exact S.y_orthogonal' a i
  have tab : (A*B).trace = 0 := by
    unfold A B
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (T.v a),
      show star (S.y a j) ⬝ᵥ T.v a = 0 from S.y_orthogonal' a j, mul_zero]
  have h := T.second_moment A B
  rw [tab, ta, mul_zero, zero_mul, add_zero] at h
  have hs := (mul_eq_zero.mp h).resolve_left (by norm_num)
  have term (k : Label) : S.Z a i k * S.Z a j k * overlap (T.v k) z =
      (5*(Real.sqrt 5 : ℂ)/4) * ((A*T.P k).trace * (B*T.P k).trace) := by
    unfold A B
    rw [T.dyad_pair, T.dyad_pair]
    by_cases e : k = a
    · rw [e, S.Z_last, S.y_orthogonal']
      ring
    rw [S.Z_right a i k, S.Z_right a j k, S.mark_reverse a k e]
    unfold T
    ring
  rw [sum_congr rfl (fun k _ => term k), ← mul_sum, hs, mul_zero]

theorem Z_bilinear (a i j : Label) :
    (∑ k, S.Z a i k * S.Z a j k) = 0 := by
  let T := S.dephaseAt a
  have term (k : Label) : S.Z a i k * S.Z a j k =
      (Real.sqrt 5 : ℂ) * (S.Z a i k * S.Z a j k * overlap (T.v k) (T.v a)) := by
    by_cases e : k = a
    · rw [e, S.Z_last]
      ring
    rw [S.mark_reverse a k e]
    linear_combination -(S.Z a i k * S.Z a j k / 5)*radical_sq
  rw [sum_congr rfl (fun k _ => term k), ← mul_sum, S.Z_polarized, mul_zero]

theorem Z_sum_sq (a i : Label) : (∑ k, S.Z a i k^2) = 0 := by
  simp only [sq, S.Z_bilinear]

theorem Z_tensor_mixed (a i j : Label) :
    (∑ k, S.Z a i k ^ 2 * S.Z a k j) = 0 := by
  have term (k : Label) : S.Z a i k ^ 2 * S.Z a k j =
      ((Real.sqrt 5 : ℂ)/2) * (S.Z a i k * S.Z a i k *
        overlap ((S.dephaseAt a).v k) (S.y a j)) := by
    rw [S.Z_left a k j]
    ring
  rw [sum_congr rfl (fun k _ => term k), ← mul_sum, S.Z_polarized, mul_zero]

end Sic4.SIC
