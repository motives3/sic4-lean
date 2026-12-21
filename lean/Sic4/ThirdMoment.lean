import Sic4.ThirdSign

/-! The one remaining scalar equation for the five moving phases. -/

noncomputable section
namespace Sic4.SIC
open Finset

def phaseMoment (t : Finset Label) (z : Label → ℂ) : ℂ :=
  ∑ i ∈ t, (z i - (z i)⁻¹) * thirdM (Real.sqrt 5) (z i) * ((z i)⁻¹) ^ 5 *
    (thirdPoly (Real.sqrt 5) (∏ j ∈ t, z j) (-(z i))) ^ 2

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label}

theorem ThirdData.laurent (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    phaseMoment (thirdReps σ) (S.phase W) =
      40/3 * ((∏ i ∈ thirdReps σ, S.phase W i)^2 - 1) := by
  obtain ⟨ht,_,hu,h1,h2⟩ := d.five ho
  have inv (i : Label) (hi : i ∈ thirdReps σ) :
      (S.phase W i)⁻¹ = star (S.phase W i) := by
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.star_def, Complex.mul_conj, hu i hi, Complex.ofReal_one]
  refine third_laurent _ _ _ _ ht
    (by exact_mod_cast Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0)) ?_ h1 h2 ?_ ?_ ?_
  · intro i hi he
    have h := hu i hi
    rw [he, map_zero] at h
    exact zero_ne_one h
  · rw [sum_congr rfl inv, ← star_sum, h1]
    simp
  · have eq (i : Label) (hi : i ∈ thirdReps σ) :
        ((S.phase W i)⁻¹)^2 = star (S.phase W i ^ 2) := by rw [inv i hi, star_pow]
    rw [sum_congr rfl eq, ← star_sum, h2, star_one]
  · intro i hi
    rw [← d.factor ho]
    exact prod_eq_zero hi (sub_self _)

theorem ThirdData.unique_product (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    phaseMoment (thirdReps σ) (S.phase W) = 0 ↔
      (∏ i ∈ thirdReps σ, S.phase W i) = 1 := by
  rw [d.laurent ho, mul_eq_zero, or_iff_right (by norm_num : (40/3 : ℂ) ≠ 0),
    sub_eq_zero]
  exact ⟨d.sign ho, fun h => by rw [h, one_pow]⟩

end Sic4.SIC
