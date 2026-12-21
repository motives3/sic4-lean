import Sic4.TernaryDivisors

/-! A rank bound from a triangular pairing of Laurent characters. -/
noncomputable section
namespace Sic4.Flow
open Finset

variable {E K I A T : Type} [Field K] [Fintype I] [Fintype E] [Fintype A] [LinearOrder T]

def laurent (P : I → E → K) (m : E → ℤ) (i : I) := ∏ e, P i e ^ m e

omit [Fintype I] in
theorem laurent_add (P : I → E → K) (nz : ∀ i e, P i e ≠ 0) (m v : E → ℤ) (i : I) :
    laurent P (m+v) i = laurent P m i * laurent P v i := by
  unfold laurent
  simp only [Pi.add_apply, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ => zpow_add₀ (nz i e) _ _

/-- Each column can be shifted to the same nonzero moment while
annihilating the preceding columns. The points need not be distinct. -/
theorem laurent_independent (P : I → E → K) (nz : ∀ i e, P i e ≠ 0)
    (c : I → K) (m : E → ℤ) (lead : ∑ i, c i * laurent P m i ≠ 0)
    (f : A → E → ℤ) (key : A → T) (inj : Function.Injective key)
    (off : ∀ u v, key v < key u → ∑ i, c i * laurent P (m - f u + f v) i = 0) :
    LinearIndependent K (fun a => laurent P (f a)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro b dep d
  by_contra bd
  let s := univ.filter fun k => b k ≠ 0
  obtain ⟨k,hk,top⟩ := exists_max_image s key ⟨d,mem_filter.mpr ⟨mem_univ _,bd⟩⟩
  have pair : ∑ j, b j * (∑ i, c i * laurent P (m - f k + f j) i) = 0 := by
    simp only [mul_sum,laurent_add P nz]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have ai := congrFun dep i
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ai
    calc
      _ = c i * laurent P (m - f k) i * (∑ j, b j * laurent P (f j) i) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ai,mul_zero]
  have zero (j : A) (_ : j ∈ univ) (ne : j ≠ k) :
      b j * (∑ i, c i * laurent P (m - f k + f j) i) = 0 := by
    by_cases q : b j = 0
    · rw [q,zero_mul]
    have lt := lt_of_le_of_ne (top j (mem_filter.mpr ⟨mem_univ _,q⟩)) (fun e => ne (inj e))
    rw [off k j lt,mul_zero]
  rw [sum_eq_single_of_mem k (mem_univ _) zero,sub_add_cancel] at pair
  exact mul_ne_zero (mem_filter.mp hk).2 lead pair

/-- Projected alphabets suffice when the evaluation points are indexed
by their distinct values on the free coordinates. -/
theorem laurent_bound (P : I → E → K) (nz : ∀ i e, P i e ≠ 0)
    (c : I → K) (m : E → ℤ) (lead : ∑ i, c i * laurent P m i ≠ 0)
    (f : A → E → ℤ) (key : A → T) (inj : Function.Injective key)
    (off : ∀ u v, key v < key u → ∑ i, c i * laurent P (m - f u + f v) i = 0) :
    Fintype.card A ≤ Fintype.card I := by
  simpa only [Module.finrank_pi] using
    (laurent_independent P nz c m lead f key inj off).fintype_card_le_finrank

end Sic4.Flow
