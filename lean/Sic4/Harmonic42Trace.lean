import Sic4.HarmonicBase

/-! The symmetric six-slot functional of bidegree (4,2) has zero contraction
in any positive-negative pair when the four other slots coincide. -/

noncomputable section
namespace Sic4.SIC
open Finset

variable (S : SIC) (a : Label)
local notation "Zₐ" => S.Z a

def low42 (i j k n : Label) : ℂ :=
  ∑ x, Zₐ i x * Zₐ j x * Zₐ k x * Zₐ x n

def residual42 (i j k l m n : Label) : ℂ :=
  7 * (∑ x, Zₐ i x * Zₐ j x * Zₐ k x * Zₐ l x * Zₐ x m * Zₐ x n) -
    (Zₐ i m * S.low42 a j k l n + Zₐ j m * S.low42 a i k l n +
     Zₐ k m * S.low42 a i j l n + Zₐ l m * S.low42 a i j k n +
     Zₐ i n * S.low42 a j k l m + Zₐ j n * S.low42 a i k l m +
     Zₐ k n * S.low42 a i j l m + Zₐ l n * S.low42 a i j k m)

theorem residual42_swap12 (i j k l m n : Label) :
    S.residual42 a i j k l m n = S.residual42 a j i k l m n := by
  simp only [residual42, low42, mul_assoc, mul_comm]
  ring

theorem residual42_swap13 (i j k l m n : Label) :
    S.residual42 a i j k l m n = S.residual42 a k j i l m n := by
  simp only [residual42, low42, mul_assoc, mul_comm]
  ring

theorem residual42_swap14 (i j k l m n : Label) :
    S.residual42 a i j k l m n = S.residual42 a l j k i m n := by
  simp only [residual42, low42, mul_assoc, mul_comm, mul_left_comm]
  ring

theorem residual42_swap56 (i j k l m n : Label) :
    S.residual42 a i j k l m n = S.residual42 a i j k l n m := by
  simp only [residual42, low42, mul_assoc, mul_comm, mul_left_comm]
  ring

private theorem low42_l (r : Label) :
    (∑ i, Zₐ r i * S.low42 a i r r r) = 5 * S.low42 a r r r r := by
  unfold low42
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = (∑ i, Zₐ r i * Zₐ i x) * Zₐ r x * Zₐ r x * Zₐ x r := by
      simp only [sum_mul, mul_assoc]
    _ = _ := by rw [S.Z_contract]; ring

private theorem low42_r (r : Label) :
    (∑ i, Zₐ i r * S.low42 a r r r i) = 5 * S.low42 a r r r r := by
  unfold low42
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = Zₐ r x * Zₐ r x * Zₐ r x * ∑ i, Zₐ x i * Zₐ i r := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [S.Z_contract]; ring

private theorem low42_zero (r : Label) : (∑ i, S.low42 a i r r i) = 0 := by
  unfold low42
  rw [sum_comm, ← mul_zero (5:ℂ), ← S.Z_sum_sq a r, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = (∑ i, Zₐ x i * Zₐ i x) * Zₐ r x ^ 2 := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [S.Z_contract, S.Z_diag]
      split
      · subst x
        rw [S.Z_last]
        ring
      · ring

private theorem tensor42 (r : Label) :
    (∑ i, ∑ x, Zₐ i x * Zₐ r x * Zₐ r x * Zₐ r x * Zₐ x i * Zₐ x r) =
    5 * S.low42 a r r r r := by
  unfold low42
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = Zₐ r x ^ 3 * ((∑ i, Zₐ x i * Zₐ i x) * Zₐ x r) := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [S.Z_contract, mul_assoc (5:ℂ), S.Z_diag_left]; ring

theorem residual42_trace (r : Label) : (∑ i, S.residual42 a i r r r i r) = 0 := by
  unfold residual42
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, S.tensor42,
    S.Z_trace_sum, S.low42_l, S.low42_r, S.low42_zero]
  ring

end Sic4.SIC
