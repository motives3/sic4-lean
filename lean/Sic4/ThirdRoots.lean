import Sic4.ThirdMixed
import Sic4.ThirdBasis
import Sic4.ThirdDistance

/-! The five orbit phases of every order-three projective symmetry.
No assumption on the full symmetry group or on distinct roots is used. -/

noncomputable section
namespace Sic4.SIC
open Finset

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label}

theorem ThirdData.phase_product (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    (∏ i ∈ thirdReps σ, S.phase W i) = 1 := by
  obtain ⟨B,w,h1,h2,hw,hs,ha,hb⟩ := d.spectral_basis
  have e := d.entries ho B w h1 h2 hw hs ha hb
  let u := fun j => seedU (S.entryRay B j)
  apply (d.unique_product ho).mp
  apply d.moment_of_distances ho u
  · intro i hi j hj hne
    dsimp only [u]
    rw [e.star_u, e.star_u, mul_right_comm]
    exact ThirdEntries.distance d e hw hs i j hi hj hne ho
  · let c := (Real.sqrt 5 : ℂ) * (w - w^2)
    rw [← mul_zero c, ← e.mixed hw (d.five ho).1, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ThirdEntries.phase_diff d e hs i hi, ThirdEntries.thirdM_eq d e hw hs i hi, e.sq_m i hi]
    dsimp only [u, c, imbalance]
    ring

theorem ThirdData.roots (d : S.ThirdData W σ a) (ho : orderOf σ = 3) (X : ℂ) :
    (∏ i ∈ thirdReps σ, (X - S.phase W i)) =
      X^5 - (Real.sqrt 5 : ℂ)*X^4 + 2*X^3 - 2*X^2 + (Real.sqrt 5 : ℂ)*X - 1 := by
  rw [d.factor ho, d.phase_product ho, thirdPoly, mul_one, mul_one]

/-- At least one moving triplet has phase 1. -/
theorem ThirdData.one_triplet (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    ∃ i ∈ thirdReps σ, S.phase W i = 1 := by
  have h := d.roots ho 1
  have hh : (∏ i ∈ thirdReps σ, (1 - S.phase W i)) = 0 := by rw [h]; ring
  obtain ⟨i,hi,e⟩ := prod_eq_zero_iff.mp hh
  exact ⟨i,hi,(sub_eq_zero.mp e).symm⟩

theorem third_orbit_polynomial (S : SIC) (σ : Equiv.Perm Label)
    (h : σ ∈ S.symmetryGroup) (ho : orderOf σ = 3) :
    ∃ (a : Label) (W : Mat), S.ThirdData W σ a ∧ (thirdReps σ).card = 5 ∧
      (∀ X : ℂ, (∏ i ∈ thirdReps σ, (X - S.phase W i)) =
        X^5 - (Real.sqrt 5 : ℂ)*X^4 + 2*X^3 - 2*X^2 + (Real.sqrt 5 : ℂ)*X - 1) := by
  obtain ⟨a,W,d⟩ := S.third_structure h ho
  exact ⟨a,W,d,(d.five ho).1,d.roots ho⟩

end Sic4.SIC
