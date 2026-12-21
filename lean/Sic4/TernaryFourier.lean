import Sic4.TernaryCertDef

/-! Character orthogonality and inversion on the four-by-four grid. -/
namespace Sic4.Walsh
open Finset

variable {F : Type} [Field F] {i : F}

private theorem phase_add_one (hi : i ^ 2 = -1) (k u v : Fin 4) :
    i ^ (k.val * (u+v).val) = i ^ (k.val * u.val) * i ^ (k.val * v.val) := by
  have fourth : (i ^ k.val) ^ 4 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [pow_mul i 2 2, hi, neg_sq, one_pow, one_pow]
  rw [pow_mul, pow_mul, pow_mul, ← pow_add]
  change (i ^ k.val) ^ ((u.val + v.val) % 4) = _
  conv =>
    rhs
    rw [← Nat.mod_add_div (u.val+v.val) 4, pow_add, pow_mul, fourth, one_pow, mul_one]

theorem phaseChar_add (hi : i ^ 2 = -1) (k u v : Site) :
    phaseChar i k (u + v) = phaseChar i k u * phaseChar i k v := by
  simp only [phaseChar, Prod.fst_add, Prod.snd_add, pow_add, phase_add_one hi]
  ac_rfl

variable [CharP F 3]

private theorem phase_sum_one (hi : i ^ 2 = -1) (u : Fin 4) :
    ∑ k : Fin 4, i ^ (k.val * u.val) = if u = 0 then 1 else 0 := by
  have three : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h3 : i ^ 3 = -i := by rw [pow_succ, hi, neg_one_mul]
  have h4 : i ^ 4 = 1 := by rw [pow_succ, h3, neg_mul, ← sq, hi, neg_neg]
  have h6 : i ^ 6 = -1 := by rw [show (6:ℕ) = 4+2 by rfl, pow_add, h4,hi,one_mul]
  have h9 : i ^ 9 = i := by rw [show (9:ℕ) = 6+3 by rfl,pow_add, h6,h3,neg_one_mul,neg_neg]
  fin_cases u <;> norm_num [Fin.sum_univ_succ, hi, h3, h4, h6, h9]
  linear_combination three

theorem phaseChar_orthog (hi : i ^ 2 = -1) (u : Site) :
    ∑ k, phaseChar i k u = if u = 0 then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [phaseChar,pow_add,← mul_sum, ← sum_mul, phase_sum_one hi]
  by_cases a : u.1 = 0 <;> by_cases b : u.2 = 0 <;> simp [Prod.ext_iff, a, b]

theorem phaseChar_inj (hi : i ^ 2 = -1) (f : Site → F)
    (h : ∀ k, ∑ u, phaseChar i k (-u) * f u = 0) : ∀ u, f u = 0 := by
  intro u
  have hm : ∑ k, phaseChar i k u * (∑ v, phaseChar i k (-v) * f v) = 0 := by simp [h]
  simp only [mul_sum, ← mul_assoc, ← phaseChar_add hi] at hm
  rw [sum_comm] at hm
  simpa only [← sum_mul, phaseChar_orthog hi, ← sub_eq_add_neg, sub_eq_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true] using hm

end Sic4.Walsh
