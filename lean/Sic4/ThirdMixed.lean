import Sic4.ThirdEntryDef
import Sic4.ThirdProduct

/-! The mixed moment, in the coordinates of the rank-one matrices.
The variables u and m represent the conjugate of the first moving
coordinate and the product of the other two moving coordinates. -/

noncomputable section
namespace Sic4.SIC
open Finset
open scoped Matrix

def seedU (R : Mat) : ℂ := 5/2 * R 0 1
def seedM (R : Mat) : ℂ := 25/4 * (R 2 0 * R 3 0)
def imbalance (R : Mat) : ℂ := R 2 2 - R 3 3

namespace ThirdEntries

variable {S : SIC} {W B : Mat} {σ : Equiv.Perm Label} {a : Label} {w : ℂ}
  (e : S.ThirdEntries W σ a B w)
local notation "R" => S.entryRay B
local notation "t" => thirdReps σ

include e

theorem star_at (i : Label) (j k : Fin 4) : star (R i j k) = R i k j := by
  rw [← Matrix.conjTranspose_apply, e.hermitian]

theorem star_u (i : Label) : star (seedU (R i)) = 5/2 * R i 1 0 := by
  rw [seedU, star_mul, e.star_at]
  norm_num
  ring

theorem sq_u (i : Label) (hi : i ∈ t) :
    seedU (R i) * star (seedU (R i)) = 5/4 * R i 1 1 := by
  rw [e.star_u, seedU, mul_mul_mul_comm, e.minor, e.first i hi]
  ring

theorem sq_m (i : Label) (hi : i ∈ t) :
    seedM (R i) * star (seedM (R i)) = 25/16 * R i 2 2 * R i 3 3 := by
  rw [seedM, star_mul, star_mul, e.star_at, e.star_at]
  have h2 := e.minor i 2 0 0 2
  have h3 := e.minor i 3 0 0 3
  rw [e.first i hi] at h2 h3
  norm_num
  linear_combination 625/16 * (R i 3 0 * R i 0 3) * h2 + 125/16 * R i 2 2 * h3

private theorem zero_off (hw : w^2 + w + 1 = 0)
    (j k : Fin 4) (hj : j = 0 ∨ j = 1) (hk : k = 0 ∨ k = 1) :
    (∑ i ∈ t, R i 2 j * R i 3 k) = 0 := by
  have ew : w * w^2 = 1 := by linear_combination (w-1)*hw
  have gew : eigen3 w 2 * eigen3 w 3 = eigen3 w j * eigen3 w k := by
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
      simp [eigen3,ew]
  have h := e.moment 2 j 3 k gew
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp +decide [e.fixed, Matrix.single] at h <;> exact h

private theorem zero_diag (j k : Fin 4) (hj : j = 0 ∨ j = 1) (hk : k = 0 ∨ k = 1) :
    (∑ i ∈ t, imbalance (R i) * R i j k) = 0 := by
  have eg : eigen3 w j = eigen3 w k := by
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> rfl
  have h2 := e.moment 2 2 j k (by rw [eg])
  have h3 := e.moment 3 3 j k (by rw [eg])
  simp only [imbalance, sub_mul, sum_sub_distrib]
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp +decide [e.fixed, Matrix.single] at h2 h3 <;>
    first | (rw [h2,h3]; ring) | linear_combination (h2-h3)/3

theorem seed_interpolation (hw : w^2 + w + 1 = 0) :
    (∑ i ∈ t, seedM (R i)) = 0 ∧
    (∑ i ∈ t, seedM (R i) * seedU (R i)) = 0 ∧
    (∑ i ∈ t, seedM (R i) * seedU (R i)^2) = 0 := by
  have h (i : Label) (hi : i ∈ t) : seedM (R i) * seedU (R i) =
      25/8 * (R i 2 1 * R i 3 0) := by
    have e2 := e.minor i 2 0 0 1
    rw [e.first i hi] at e2
    unfold seedM seedU
    linear_combination 125/8 * R i 3 0 * e2
  have k (i : Label) (hi : i ∈ t) : seedM (R i) * seedU (R i)^2 =
      25/16 * (R i 2 1 * R i 3 1) := by
    have e3 := e.minor i 3 0 0 1
    rw [e.first i hi] at e3
    rw [sq, ← mul_assoc, h i hi, seedU]
    linear_combination 125/16 * R i 2 1 * e3
  rw [sum_congr rfl h, sum_congr rfl k]
  simp only [seedM, ← mul_sum, e.zero_off hw 0 0 (.inl rfl) (.inl rfl),
    e.zero_off hw 1 0 (.inr rfl) (.inl rfl), e.zero_off hw 1 1 (.inr rfl) (.inr rfl),
    mul_zero, and_self]

theorem mixed (hw : w^2 + w + 1 = 0) (ht : (thirdReps σ).card = 5) :
    (∑ i ∈ t, imbalance (R i) * (seedM (R i) * star (seedM (R i))) *
      (differences t (fun j => seedU (R j)) i *
      star (differences t (fun j => seedU (R j)) i))) = 0 := by
  obtain ⟨h0,h1,h2⟩ := e.seed_interpolation hw
  refine mixed_zero _ _ _ _ ht h0 h1 h2 ?_ ?_ ?_ ?_
  · have h := e.zero_diag 0 0 (.inl rfl) (.inl rfl)
    rw [sum_congr rfl (fun i hi => by rw [e.first i hi] :
      ∀ i ∈ t, imbalance (R i) * R i 0 0 = imbalance (R i) * (1/5)), ← sum_mul] at h
    linear_combination 5*h
  · simp only [seedU, mul_left_comm _ (5/2:ℂ),
      ← mul_sum, e.zero_diag 0 1 (.inl rfl) (.inr rfl), mul_zero]
  · simp only [e.star_u, mul_left_comm _ (5/2:ℂ),
      ← mul_sum, e.zero_diag 1 0 (.inr rfl) (.inl rfl), mul_zero]
  · dsimp only
    rw [sum_congr rfl (show ∀ i ∈ t, imbalance (R i) * (seedU (R i) * star (seedU (R i))) =
      (5/4:ℂ) * (imbalance (R i) * R i 1 1) from fun i hi => by rw [e.sq_u i hi]; ring)]
    rw [← mul_sum, e.zero_diag 1 1 (.inr rfl) (.inr rfl), mul_zero]

end ThirdEntries
end Sic4.SIC
