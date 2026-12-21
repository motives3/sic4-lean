import Sic4.ThirdInterpolation
import Sic4.ThirdMoment

/-! Conversion of the mixed interpolation moment into a Laurent sum. -/

noncomputable section
namespace Sic4.SIC
open Finset

private theorem distance_product (t : Finset Label) (z u : Label → ℂ) (ht : t.card = 5)
    (hu : ∀ i ∈ t, z i ≠ 0)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      12 * z i * z j * (u i - u j) * (star (u i) - star (u j)) = 5*(z i+z j)^2)
    (i : Label) (hi : i ∈ t) :
    (5:ℂ)^5 * ((z i)⁻¹)^5 * (∏ j ∈ t, (-z i - z j))^2 =
      (12:ℂ)^5 * (5/3) * (∏ j ∈ t, z j) * (differences t u i * star (differences t u i)) := by
  let f (j : Label) := if j = i then (5/3 : ℂ) else
    (u i - u j) * star (u i - u j)
  have fprod : (∏ j ∈ t, f j) = (differences t u i * star (differences t u i)) * (5/3) := by
    rw [← prod_erase_mul _ f hi]
    unfold differences
    rw [star_prod, ← prod_mul_distrib]
    congr 1
    · exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    · simp [f]
  have term (j : Label) (hj : j ∈ t) :
      5 * (-z i - z j)^2 = (12*z i) * z j * f j := by
    by_cases h : j = i
    · subst j
      simp only [f, if_true]
      ring
    simp only [f, if_neg h, star_sub]
    linear_combination -(hd i hi j hj (Ne.symm h))
  have p := prod_congr (s₁ := t) rfl term
  rw [prod_mul_distrib, prod_const, prod_pow, prod_mul_distrib, prod_mul_distrib, prod_const,
    ht, fprod, mul_pow] at p
  calc
    _ = ((z i)⁻¹)^5 * (5^5 * (∏ j ∈ t, (-z i - z j))^2) := by ring
    _ = ((z i)⁻¹ * z i)^5 * (12^5 * (5/3) * (∏ j ∈ t, z j) *
        (differences t u i * star (differences t u i))) := by rw [p,mul_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ (hu i hi), one_pow, one_mul]

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label}

theorem ThirdData.moment_of_distances (d : S.ThirdData W σ a) (ho : orderOf σ = 3)
    (u : Label → ℂ)
    (hd : ∀ i ∈ thirdReps σ, ∀ j ∈ thirdReps σ, i ≠ j →
      12 * S.phase W i * S.phase W j * (u i - u j) * (star (u i) - star (u j)) =
        5*(S.phase W i+S.phase W j)^2)
    (hm : (∑ i ∈ thirdReps σ, (S.phase W i - (S.phase W i)⁻¹) *
        thirdM (Real.sqrt 5) (S.phase W i) *
        (differences (thirdReps σ) u i * star (differences (thirdReps σ) u i))) = 0) :
    phaseMoment (thirdReps σ) (S.phase W) = 0 := by
  obtain ⟨ht,_,hu,_,_⟩ := d.five ho
  have nz (i : Label) (hi : i ∈ thirdReps σ) : S.phase W i ≠ 0 := by
    intro h
    have hh := hu i hi
    rw [h, map_zero] at hh
    exact zero_ne_one hh
  let c := (12:ℂ)^5 * (5/3) * ∏ j ∈ thirdReps σ, S.phase W j
  apply mul_left_cancel₀ (by norm_num : (5:ℂ)^5 ≠ 0)
  rw [mul_zero, ← mul_zero c]
  conv => rhs; rw [← hm]
  unfold phaseMoment
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← d.factor ho]
  unfold c
  linear_combination (S.phase W i - (S.phase W i)⁻¹) * thirdM (Real.sqrt 5) (S.phase W i) *
    distance_product _ _ _ ht nz hd i hi

end Sic4.SIC
