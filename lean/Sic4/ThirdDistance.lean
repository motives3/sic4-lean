import Sic4.ThirdEntries
import Sic4.ThirdElimination

/-! Pairwise distances and products of the simple-coordinate probabilities,
expressed in the five moving phases. -/

noncomputable section
namespace Sic4.SIC.ThirdEntries
open Matrix
open scoped Matrix

private theorem fourier (q w A C D A' C' D' : ℂ)
    (hq : q ^ 2 = 5) (hw : w ^ 2 + w + 1 = 0) :
    (q * (A + w * C + w ^ 2 * D)) * (q * (A' + w ^ 2 * C' + w * D')) +
    (q * (A' + w * C' + w ^ 2 * D')) * (q * (A + w ^ 2 * C + w * D)) =
    5 * (3 * (A * A' + C * C' + D * D') - (A + C + D) * (A' + C' + D')) := by
  linear_combination
    ((A + w * C + w ^ 2 * D) * (A' + w ^ 2 * C' + w * D') +
      (A' + w * C' + w ^ 2 * D') * (A + w ^ 2 * C + w * D)) * hq +
    5 * (A * (C' + D') + A' * (C + D) + 2 * (w - 1) * (C * C' + D * D') +
      (w ^ 2 - w + 1) * (C * D' + D * C')) * hw

private theorem factors (z z' X Y X' Y' T T' : ℂ)
    (h : z * z'⁻¹ + z' * z⁻¹ =
      5 * (3 * ((1/5 + T) * (1/5 + T') + (1/5 - 1/5 * (1/5) - T * T' -
        Y * X' - X * Y')) - 1))
    (hxy : Y * X = 1/5 * T) (hxy' : Y' * X' = 1/5 * T')
    (hz : z * z⁻¹ = 1) (hz' : z' * z'⁻¹ = 1) :
    12 * z * z' * (5/2 * X - 5/2 * X') * (5/2 * Y - 5/2 * Y') = 5 * (z + z') ^ 2 := by
  have eq : z * z'⁻¹ + z' * z⁻¹ + 2 = 15 * (X - X') * (Y - Y') := by
    linear_combination h - 15 * hxy - 15 * hxy'
  linear_combination -5 * z * z' * eq + 5 * z ^ 2 * hz' + 5 * z' ^ 2 * hz

private theorem product (z q A C D : ℂ) (hq : q ^ 2 = 5)
    (hd : A + C + D = 1)
    (h : z * z⁻¹ + z * z⁻¹ = 5 * (3 * (A * A + C * C + D * D) - 1))
    (hs : z + z⁻¹ = q * (2 * A - C - D)) (hz : z * z⁻¹ = 1) :
    thirdM q z = 25/16 * C * D := by
  have v : z + z⁻¹ = q * (3 * A - 1) := by linear_combination hs - q * hd
  unfold thirdM
  rw [v, mul_pow, hq, ← mul_assoc q, ← sq, hq]
  linear_combination 5/96 * (-h + 2 * hz - 15 * (C + D + 1 - A) * hd)

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label} {B : Mat} {w : ℂ}
    (d : S.ThirdData W σ a) (e : S.ThirdEntries W σ a B w)
    (hw : w ^ 2 + w + 1 = 0) (hs : star w = w ^ 2)

private theorem sqrt_sq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0)

include d in
private theorem normalized (i : Label) (hi : i ∈ thirdReps σ) :
    S.phase W i * (S.phase W i)⁻¹ = 1 ∧ (S.phase W i)⁻¹ = star (S.phase W i) := by
  have hia : i ≠ a := by
    intro h
    subst i
    have hfa : σ a = a := (Finset.mem_filter.mp (show a ∈ Sic4.fixed σ by simp [d.fixed_set])).2
    simp [thirdReps, hfa] at hi
  have hn := d.unit_phase i hia
  have h : S.phase W i * star (S.phase W i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hn, Complex.ofReal_one]
  exact ⟨by rw [inv_eq_of_mul_eq_one_right h, h], inv_eq_of_mul_eq_one_right h⟩

local notation "R" => S.entryRay B

include e in
private theorem diagonal (i : Label) :
    R i 0 0 + R i 1 1 + R i 2 2 + R i 3 3 = 1 := by
  simpa [trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using e.tr i

include e in
theorem phase_plus (i : Label) :
    S.phase W i = (Real.sqrt 5 : ℂ) *
      (R i 0 0 + R i 1 1 + w * R i 2 2 + w ^ 2 * R i 3 3) := by
  rw [e.phase]
  simp [Fin.sum_univ_succ, eigen3, add_assoc]

include d e hs in
theorem phase_minus (i : Label) (hi : i ∈ thirdReps σ) :
    (S.phase W i)⁻¹ = (Real.sqrt 5 : ℂ) *
      (R i 0 0 + R i 1 1 + w ^ 2 * R i 2 2 + w * R i 3 3) := by
  have hh (k : Fin 4) : star (R i k k) = R i k k := by
    simpa [conjTranspose_apply] using congrArg (fun M => M k k) (e.hermitian i)
  have hc : star (w ^ 2) = w := by rw [← hs, star_star]
  rw [(normalized d i hi).2, phase_plus e]
  have hq : star (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ) := by simp [Complex.star_def]
  simp only [StarMul.star_mul, star_add, hh, hc, hs, hq]
  ring

include d e hs in
theorem phase_diff (i : Label) (hi : i ∈ thirdReps σ) :
    S.phase W i - (S.phase W i)⁻¹ = (Real.sqrt 5 : ℂ) * (w - w ^ 2) *
      (R i 2 2 - R i 3 3) := by
  rw [phase_minus d e hs i hi, phase_plus e]
  ring

include d e hw hs in
private theorem dot (i j : Label) (hi : i ∈ thirdReps σ) (hj : j ∈ thirdReps σ) :
    S.phase W i * (S.phase W j)⁻¹ + S.phase W j * (S.phase W i)⁻¹ =
    5 * (3 * ((R i 0 0 + R i 1 1) * (R j 0 0 + R j 1 1) +
      R i 2 2 * R j 2 2 + R i 3 3 * R j 3 3) - 1) := by
  rw [phase_minus d e hs j hj, phase_minus d e hs i hi, phase_plus e i, phase_plus e j,
    fourier _ _ _ _ _ _ _ _ sqrt_sq hw, diagonal e, diagonal e, one_mul]

include d e hw hs in
theorem thirdM_eq (i : Label) (hi : i ∈ thirdReps σ) :
    thirdM (Real.sqrt 5 : ℂ) (S.phase W i) = 25/16 * R i 2 2 * R i 3 3 := by
  apply product _ _ _ _ _ sqrt_sq (diagonal e i) (dot d e hw hs i i hi hi) _ (normalized d i hi).1
  rw [phase_minus d e hs i hi, phase_plus e]
  linear_combination (Real.sqrt 5 : ℂ) * (R i 2 2 + R i 3 3) * hw

include hw hs in
private theorem average_weight (j k : Fin 4) :
    1 + eigen3 w j * star (eigen3 w k) + (eigen3 w j * star (eigen3 w k)) ^ 2 =
      if j = k ∨ j < 2 ∧ k < 2 then 3 else 0 := by
  have hc : star (w ^ 2) = w := by rw [← hs, star_star]
  have h3 : w * w ^ 2 = 1 := by linear_combination (w - 1) * hw
  have h3' : w ^ 2 * w = 1 := by rw [mul_comm, h3]
  have h4 : w ^ 2 * w ^ 2 = w := by linear_combination w * h3
  have h5 : (w ^ 2) ^ 2 = w := by rw [sq (w ^ 2), h4]
  fin_cases j <;> fin_cases k <;>
    simp +decide [eigen3, hs, hc, h3, h3', h4, h5] <;>
    first | ring1 | linear_combination hw | linear_combination hw + h5

include e hw hs in
private theorem average_entry (i : Label) (j k : Fin 4) :
    (R i + R (σ i) + R (σ (σ i))) j k =
      if j = k ∨ j < 2 ∧ k < 2 then 3 * R i j k else 0 := by
  rw [Matrix.add_apply, Matrix.add_apply, e.orbit, e.orbit, e.orbit]
  calc
    _ = (1 + eigen3 w j * star (eigen3 w k) +
        (eigen3 w j * star (eigen3 w k)) ^ 2) * R i j k := by ring
    _ = _ := by rw [average_weight hw hs]; split <;> simp

include e hw hs in
private theorem pair_average (i j : Label) (hi : i ∈ thirdReps σ) (hj : j ∈ thirdReps σ)
    (hne : i ≠ j) (ho : orderOf σ = 3) :
    R i 2 2 * R j 2 2 + R i 3 3 * R j 3 3 =
      1/5 - 1/5 * (1/5) - R i 1 1 * R j 1 1 - R i 0 1 * R j 1 0 - R i 1 0 * R j 0 1 := by
  have h : (R i * (R j + R (σ j) + R (σ (σ j)))).trace = 3/5 := by
    rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, e.tr_pair _ _ hi hj hne ho]
  simp +decide [trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    average_entry e hw hs, e.first i hi, e.first j hj] at h
  linear_combination h / 3

include d e hw hs in
theorem distance (i j : Label) (hi : i ∈ thirdReps σ) (hj : j ∈ thirdReps σ)
    (hne : i ≠ j) (ho : orderOf σ = 3) :
    12 * S.phase W i * S.phase W j *
      (5/2 * R i 1 0 - 5/2 * R j 1 0) * (5/2 * R i 0 1 - 5/2 * R j 0 1) =
      5 * (S.phase W i + S.phase W j) ^ 2 := by
  apply factors _ _ _ _ _ _ (R i 1 1) (R j 1 1) _ _ _ (normalized d i hi).1 (normalized d j hj).1
  · rw [dot d e hw hs i j hi hj, e.first i hi, e.first j hj, add_assoc,
      pair_average e hw hs i j hi hj hne ho]
  · rw [e.minor i 0 1 1 0, e.first i hi]
  · rw [e.minor j 0 1 1 0, e.first j hj]

end Sic4.SIC.ThirdEntries
