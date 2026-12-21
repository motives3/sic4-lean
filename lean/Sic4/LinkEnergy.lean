import Sic4.LinkKernel

/-! A sum of nonnegative terms on the 120 edges and their incident triangles.
Each row has a prescribed nonzero total to rule out the zero vector. -/
noncomputable section
namespace Sic4.Link
open Finset

def penalty (t p q : ℝ) : ℝ := cut t ^ 2 * ((p - q)^2 + (1 - t)*p^2)

def total : ℝ := 9 * (Real.sqrt 5 - 2)

def residual (S : SIC) (w : Label → Label → ℝ) : ℝ :=
  ∑ a, (((∑ b ∈ univ.erase a, w a b) - total)^2 +
    ∑ b ∈ univ.erase a, ∑ k ∈ away a b, penalty (x S a b k) (w a b) (w b k))

theorem below_one (S : SIC) (a b k : Label) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    x S a b k ≤ 1 := by
  have n := phase_normSq S a b k ab ak bk
  rw [Complex.normSq_apply] at n
  unfold x
  nlinarith [sq_nonneg ((phase S a b k).re - 1),sq_nonneg (phase S a b k).im]

theorem penalty_nonneg {t : ℝ} (p q : ℝ) (le : t ≤ 1) : 0 ≤ penalty t p q :=
  mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr le) (sq_nonneg _)))

theorem penalty_eq {t p q : ℝ} (le : t ≤ 1) (zero : penalty t p q = 0) :
    cut t * (p - t*q) = 0 := by
  rcases mul_eq_zero.mp zero with h|h
  · rw [sq_eq_zero_iff.mp h,zero_mul]
  have pos := mul_nonneg (sub_nonneg.mpr le) (sq_nonneg p)
  have pair : p = q := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (p - q)]))
  subst q
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  rcases mul_eq_zero.mp h with e|e
  · rw [← sub_eq_zero.mp e,one_mul,sub_self,mul_zero]
  · rw [sq_eq_zero_iff.mp e,mul_zero,sub_zero,mul_zero]

variable (S : SIC) (w : Label → Label → ℝ)

private theorem local_nonneg (a b : Label) (hb : b ∈ univ.erase a)
    (k : Label) (hk : k ∈ away a b) : 0 ≤ penalty (x S a b k) (w a b) (w b k) := by
  obtain ⟨bk,ak⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
  exact penalty_nonneg _ _ (below_one S a b k (mem_erase.mp hb).1.symm ak.symm bk.symm)

theorem residual_nonneg : 0 ≤ residual S w :=
  sum_nonneg fun a _ => add_nonneg (sq_nonneg _)
    (sum_nonneg fun b hb => sum_nonneg (local_nonneg S w a b hb))

theorem residual_zero (zero : residual S w = 0) : S.IsStandard := by
  have rows := (sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ (@univ Label _)) =>
    add_nonneg (sq_nonneg ((∑ b ∈ univ.erase a, w a b) - total))
      (sum_nonneg fun b hb => sum_nonneg (local_nonneg S w a b hb)))).mp zero
  have eq : equations S w := by
    intro a b k ab ak bk
    have row := rows a (mem_univ a)
    have z := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (sum_nonneg fun i hi => sum_nonneg (local_nonneg S w a i hi))).mp row
    have hb : b ∈ univ.erase a := by simp [ab.symm]
    have local_sum := (sum_eq_zero_iff_of_nonneg (fun i hi =>
      sum_nonneg (local_nonneg S w a i hi))).mp z.2 b hb
    exact penalty_eq (below_one S a b k ab ak bk)
      ((sum_eq_zero_iff_of_nonneg (local_nonneg S w a b hb)).mp local_sum k
        (by simp [away,ak.symm,bk.symm]))
  apply eq.standard
  by_contra absent
  have vanish : ∑ b ∈ univ.erase (0 : Label), w 0 b = 0 := by
    apply sum_eq_zero
    intro b hb
    by_contra live
    exact absent ⟨0,b,(mem_erase.mp hb).1.symm,live⟩
  have z := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (sum_nonneg fun i hi => sum_nonneg (local_nonneg S w 0 i hi))).mp (rows 0 (mem_univ _))
  have bad := sub_eq_zero.mp (sq_eq_zero_iff.mp z.1)
  rw [vanish,total] at bad
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem residual_of_rows (row : ∀ a, (∑ b ∈ univ.erase a, w a b) = total)
    (hit : ∀ a b k, a ≠ b → a ≠ k → b ≠ k → cut (x S a b k) = 0 ∨
      (w a b = 0 ∧ w b k = 0) ∨ (x S a b k = 1 ∧ w a b = w b k)) :
    residual S w = 0 := by
  apply sum_eq_zero
  intro a _
  rw [row,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine sum_eq_zero fun b hb => sum_eq_zero fun k hk => ?_
  obtain ⟨bk,ak⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
  rcases hit a b k (mem_erase.mp hb).1.symm ak.symm bk.symm with h|⟨h,e⟩|⟨h,e⟩
  · simp [penalty,h]
  · simp [penalty,h,e]
  · simp [penalty,h,e]

end Sic4.Link
