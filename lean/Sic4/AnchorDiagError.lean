import Sic4.AnchorErrors
import Mathlib.Data.Real.Sqrt

/-!
# Error in the sum of absolute diagonal measurements

The diagonal of a product pairs corresponding columns. Applying
Cauchy–Schwarz to all those pairs at once avoids a factor depending
on the number of columns.
-/

namespace Sic4.Anchor.Diag
open Finset Round

variable {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]

/-- Diagonal part of the multiplication by a fixed matrix. -/
theorem diagonal_product (Y : ι → ν → ℝ) (N : ι → ν → κ → ℝ) (x : κ → ℝ)
    (p q : ℝ) (hY : rect Y ≤ p^2) (hN : tensor N ≤ q^2) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∑ i, |∑ a, applyT Y N i i a * x a|) ≤ p*q*Real.sqrt (sqNorm x) := by
  let T (l : ι) (i : ν) := ∑ a, N l i a * x a
  have hx : 0 ≤ sqNorm x := sum_nonneg fun _ _ => sq_nonneg _
  have bound : rect T ≤ q^2 * sqNorm x := by
    refine le_trans (b := tensor N * sqNorm x) ?_ (mul_le_mul_of_nonneg_right hN hx)
    simp only [tensor,rect,sum_mul]
    exact sum_le_sum fun l _ => sum_le_sum fun i _ =>
      sum_mul_sq_le_sq_mul_sq univ (N l i) x
  have form (i : ν) : (∑ a, applyT Y N i i a * x a) = ∑ l, Y l i * T l i := by
    simp only [applyT,T,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  calc
    _ ≤ ∑ l, ∑ i, |Y l i| * |T l i| := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [form]
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun l => Y l i * T l i) univ
    _ ≤ _ := by
      have h := sum_mul_sq_le_sq_mul_sq ((univ : Finset ι) ×ˢ (univ : Finset ν))
        (fun z => |Y z.1 z.2|) (fun z => |T z.1 z.2|)
      simp only [sum_product,sq_abs] at h
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt hx,mul_assoc]
      exact h.trans (mul_le_mul hY bound (rect_nonneg T) (sq_nonneg _))

/-- The diagonal error for one block, with a variable bound for the
coefficient tensor of the uncompressed block. -/
theorem diagonal_error (K Y : ι → ν → ℝ) (M : ι → ι → κ → ℝ) (x : κ → ℝ) (m : ℝ)
    (hY : rect Y ≤ 40^2) (hE : rect (K-Y) ≤ (1/2^25)^2) (hM : tensor M ≤ m^2)
    (hm : 0 ≤ m) :
    (∑ i, |∑ a, (compress K M i i a - compress Y M i i a)*x a|) ≤
      81*(1/2^25)*m*Real.sqrt (sqNorm x) := by
  have hK : rect K ≤ 41^2 := (kernel_size hY hE).trans (by norm_num)
  have first := diagonal_product K (Round.flip (applyT (K-Y) M)) x 41 ((1/2^25)*m) hK
    (by rw [tensor_flip,mul_pow]; exact product_le hE hM) (by norm_num) (by positivity)
  have second := diagonal_product (K-Y) (Round.flip (applyT Y M)) x (1/2^25) (40*m) hE
    (by rw [tensor_flip,mul_pow]; exact product_le hY hM) (by norm_num) (by positivity)
  have form : compress K M - compress Y M =
      applyT K (Round.flip (applyT (K-Y) M)) + applyT (K-Y) (Round.flip (applyT Y M)) := by
    rw [sub_applyT K Y M,flip_sub,applyT_sub,sub_applyT,sub_add_sub_cancel]
    rfl
  change (∑ i, |∑ a, (compress K M - compress Y M) i i a * x a|) ≤ _
  rw [form]
  refine le_trans ?_ ((add_le_add first second).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,add_mul,sum_add_distrib]
  exact abs_add_le _ _

end Sic4.Anchor.Diag
