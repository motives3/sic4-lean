import Sic4.Basic

/-! A Laurent identity for the five moving phases of a symmetry of order three.
Reducing modulo the root polynomial leaves only moments of orders −2 through 2.
All polynomial identities are checked over ℂ, with no distinct-root assumption. -/

noncomputable section
namespace Sic4

open Finset

def thirdPoly (q h z : ℂ) : ℂ :=
  z ^ 5 - q * z ^ 4 + 2 * z ^ 3 - 2 * h * z ^ 2 + q * h * z - h

def thirdM (q z : ℂ) : ℂ :=
  (5 / 144 : ℂ) * ((z + z⁻¹) ^ 2 - q * (z + z⁻¹) + 2)

private def A (q h : ℂ) := 16 * h ^ 2 + 32 * h * q - 48
private def B (q h : ℂ) := 16 * h ^ 2 * q - 32 * h + 16 * q
private def C (q h : ℂ) := 48 * h ^ 2 - 32 * h * q - 16

/-- Quotients for division by the two defining polynomials after clearing z⁻⁸. -/
private def byRoot (q h z : ℂ) : ℂ :=
    z ^ 11 + 2 * q * z ^ 10 + 10 * z ^ 9 + (6 * h + 7 * q) * z ^ 8 +
    (11 * h * q + 23) * z ^ 7 + (56 * h + 12 * q) * z ^ 6 +
    (12 * h * q + 56) * z ^ 5 + (23 * h + 11 * q) * z ^ 4 +
    (7 * h * q + 6) * z ^ 3 + 10 * h * z ^ 2 + 2 * h * q * z + h

private def byRadical (q h z : ℂ) : ℂ :=
    z ^ 14 - q * z ^ 13 + 6 * z ^ 12 + 5 * h * z ^ 11 +
    (11 - 2 * h * q) * z ^ 10 + (5 * h + q) * z ^ 9 + (14 - 14 * h ^ 2) * z ^ 8 -
    (h ^ 2 * q + 5 * h) * z ^ 7 + (2 * h * q - 11 * h ^ 2) * z ^ 6 -
    5 * h * z ^ 5 - 6 * h ^ 2 * z ^ 4 + h ^ 2 * q * z ^ 3 - h ^ 2 * z ^ 2

set_option maxHeartbeats 2000000 in
private theorem remainder (q h z : ℂ) (hq : q ^ 2 = 5) (hp : thirdPoly q h z = 0) :
    (z ^ 2 - 1) * ((z ^ 2 + 1) ^ 2 - q * z * (z ^ 2 + 1) + 2 * z ^ 2) *
      (thirdPoly q h (-z)) ^ 2 =
    A q h * z ^ 10 + B q h * (z ^ 9 - z ^ 7) + 64 * (h ^ 2 - 1) * z ^ 8 +
      C q h * z ^ 6 := by
  unfold thirdPoly at hp ⊢
  unfold A B C
  have H := congrArg (fun x => byRoot q h z * x) hp
  have K := congrArg (fun x => byRadical q h z * x) hq
  unfold byRoot at H
  unfold byRadical at K
  linear_combination H + K

private theorem reduce_root (q h z : ℂ) (hq : q ^ 2 = 5) (hu : z ≠ 0)
    (hp : thirdPoly q h z = 0) :
    (z - z⁻¹) * thirdM q z * (z⁻¹) ^ 5 * (thirdPoly q h (-z)) ^ 2 =
    5 / 144 * (A q h * z ^ 2 + B q h * (z - z⁻¹) + 64 * (h ^ 2 - 1) +
      C q h * (z⁻¹) ^ 2) := by
  have e : z * z⁻¹ = 1 := mul_inv_cancel₀ hu
  have E : z ^ 8 * ((z - z⁻¹) * thirdM q z * (z⁻¹) ^ 5) =
      5 / 144 * ((z ^ 2 - 1) * ((z ^ 2 + 1) ^ 2 - q * z * (z ^ 2 + 1) + 2 * z ^ 2)) := by
    calc
      _ = 5 / 144 * ((z ^ 2 - z * z⁻¹) *
        ((z ^ 2 + z * z⁻¹) ^ 2 - q * z * (z ^ 2 + z * z⁻¹) + 2 * z ^ 2)) *
        (z * z⁻¹) ^ 5 := by unfold thirdM; ring
      _ = _ := by rw [e, one_pow, mul_one]
  apply mul_left_cancel₀ (pow_ne_zero 8 hu)
  rw [← mul_assoc, E, mul_assoc (5 / 144 : ℂ), remainder q h z hq hp]
  have e1 : z ^ 8 * z⁻¹ = z ^ 7 := by
    calc
      _ = z ^ 7 * (z * z⁻¹) := by ring
      _ = _ := by rw [e, mul_one]
  have e2 : z ^ 8 * (z⁻¹) ^ 2 = z ^ 6 := by
    calc
      _ = z ^ 6 * (z * z⁻¹) ^ 2 := by ring
      _ = _ := by rw [e, one_pow, mul_one]
  linear_combination (5 / 144 : ℂ) * B q h * e1 - (5 / 144 : ℂ) * C q h * e2

/-- The order-three phase sum, multiplied by h. The low moments suffice even
if the five values are not distinct. -/
theorem third_laurent (z : Label → ℂ) (t : Finset Label) (q h : ℂ)
    (ht : t.card = 5) (hq : q ^ 2 = 5) (hu : ∀ i ∈ t, z i ≠ 0)
    (hs : (∑ i ∈ t, z i) = q) (hs2 : (∑ i ∈ t, z i ^ 2) = 1)
    (hsInv : (∑ i ∈ t, (z i)⁻¹) = q) (hsInv2 : (∑ i ∈ t, ((z i)⁻¹) ^ 2) = 1)
    (hp : ∀ i ∈ t, thirdPoly q h (z i) = 0) :
    (∑ i ∈ t, (z i - (z i)⁻¹) * thirdM q (z i) * ((z i)⁻¹) ^ 5 *
      (thirdPoly q h (-(z i))) ^ 2) = 40 / 3 * (h ^ 2 - 1) := by
  rw [sum_congr rfl (fun i hi => reduce_root q h (z i) hq (hu i hi) (hp i hi))]
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ht, hs, hs2, hsInv, hsInv2]
  unfold A B C
  norm_num
  ring

end Sic4
