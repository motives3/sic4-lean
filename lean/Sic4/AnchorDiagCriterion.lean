import Sic4.AnchorSeparation
import Mathlib.Data.Real.Sqrt

/-!
# Separation from diagonal measurements

A column bound for an approximate left inverse controls the Euclidean
norm through the sum of absolute measurements. The signed sum and the
total negative part suffice to bound that sum.
-/

namespace Sic4.Anchor.Diag
open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem inner_bound (u v : κ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hu : (∑ a, u a ^ 2) ≤ c^2) :
    |∑ a, u a * v a| ≤ c * Real.sqrt (sqNorm v) := by
  have hv : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hv]
  exact (sum_mul_sq_le_sq_mul_sq univ u v).trans (mul_le_mul_of_nonneg_right hu hv)

private theorem abs_total (y : ι → ℝ) :
    (∑ i, |y i|) = (∑ i, y i) + 2 * ∑ i, max 0 (-y i) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (y i) with h|h
  · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]
    ring

private theorem left_inverse [DecidableEq κ] (A : ι → κ → ℝ) (B : κ → ι → ℝ) (v : κ → ℝ)
    (hE : (∑ a, ∑ b, ((∑ i, B a i * A i b) - if a = b then (1:ℝ) else 0)^2) ≤
      (1/8)^2) :
    7/8 * sqNorm v ≤ ∑ i, (∑ a, B a i * v a) * (∑ b, A i b * v b) := by
  let E (a b : κ) := (∑ i, B a i * A i b) - if a = b then (1:ℝ) else 0
  have form : (∑ a, ∑ b, E a b * (v a * v b)) =
      (∑ i, (∑ a, B a i * v a) * (∑ b, A i b * v b)) - sqNorm v := by
    have swap : (∑ a, ∑ b, (∑ i, B a i * A i b) * (v a * v b)) =
        ∑ i, (∑ a, B a i * v a) * (∑ b, A i b * v b) := by
      simp only [sum_mul,mul_sum]
      rw [sum_comm (f := fun i b => ∑ a, B a i * v a * (A i b * v b)),sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      ring
    simp only [E,sub_mul,sum_sub_distrib,swap]
    simp [ite_mul,sqNorm,pow_two]
  have ht : (∑ a, ∑ b, (v a * v b) ^ 2) = sqNorm v ^ 2 := by
    simp only [sqNorm,pow_two,sum_mul,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  have h := sum_mul_sq_le_sq_mul_sq ((univ : Finset κ) ×ˢ univ)
    (fun p => E p.1 p.2) (fun p => v p.1 * v p.2)
  simp only [sum_product,form,ht] at h
  have hv : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
  have bound := h.trans (mul_le_mul_of_nonneg_right hE (sq_nonneg (sqNorm v)))
  rw [sub_sq_comm,← mul_pow] at bound
  linarith only [le_of_sq_le_sq bound (by positivity)]

/-- Diagonal separation with a total negative-part allowance. -/
theorem direction_eq_zero [DecidableEq κ] (A : ι → κ → ℝ) (B : κ → ι → ℝ) (v : κ → ℝ)
    (hB : ∀ i, (∑ a, B a i ^ 2) ≤ 165^2)
    (hT : (∑ a, (∑ i, A i a)^2) ≤ (1/900)^2)
    (hE : (∑ a, ∑ b, ((∑ i, B a i * A i b) - if a = b then (1:ℝ) else 0)^2) ≤
      (1/8)^2)
    (hN : (∑ i, max 0 (-(∑ a, A i a * v a))) ≤ (1/550)*Real.sqrt (sqNorm v)) :
    v = 0 := by
  let y (i : ι) := ∑ a, A i a * v a
  let z (i : ι) := ∑ a, B a i * v a
  have hv : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
  have total : (∑ i, y i) ≤ (1/900)*Real.sqrt (sqNorm v) := by
    have t := inner_bound (fun a => ∑ i, A i a) v (1/900) (by norm_num) hT
    simp only [sum_mul] at t
    rw [sum_comm] at t
    exact (le_abs_self _).trans t
  have mass : (∑ i, |y i|) ≤ (1/900 + 2/550) * Real.sqrt (sqNorm v) := by
    rw [abs_total]
    change (∑ i, max 0 (-y i)) ≤ _ at hN
    linarith only [total,hN]
  have top : (∑ i, z i * y i) ≤ 165 * (1/900 + 2/550) * sqNorm v := by
    calc
      _ ≤ ∑ i, (165 * Real.sqrt (sqNorm v)) * |y i| := by
        refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (inner_bound (fun a => B a i) v 165 (by norm_num) (hB i)) (abs_nonneg _)
      _ = (165 * Real.sqrt (sqNorm v)) * ∑ i, |y i| := (mul_sum _ _ _).symm
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left mass (by positivity :
            0 ≤ 165 * Real.sqrt (sqNorm v))).trans_eq ?_
        rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt hv]
  have low : 7/8 * sqNorm v ≤ ∑ i, z i * y i := left_inverse A B v hE
  have hz : sqNorm v ≤ 0 := by linarith only [low,top]
  funext a
  change v a = 0
  have ha : v a ^ 2 ≤ sqNorm v :=
    single_le_sum (f := fun b => v b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  nlinarith only [ha,hz]

end Sic4.Anchor.Diag
