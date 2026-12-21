import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Divided moment equations on edges at an unramified dyadic place. -/
namespace Sic4.Dyadic

variable {F : Type} [Field F] [CharP F 2]

/-- With two residues on a unit edge, the reversed first moment
determines both logarithmic second elementary sums. Here z is the
square of the nonidentity residue, and w is its reciprocal. -/
theorem log_second_sums (z w s t s' t' A B : F)
    (inv : z * w = 1) (diff : z ≠ 1)
    (f : s + t = 1) (r : s' + t' = 1)
    (fa : s' = s) (fb : t' = w * t)
    (front : s = 1 → A + z * B = 1 + z)
    (back : s' = 1 → A + w * B = 1 + w) :
    t = 0 ∧ s = 1 ∧ A = 1 ∧ B = 1 := by
  have ne : w ≠ 1 := by
    intro h
    rw [h,mul_one] at inv
    exact diff inv
  have t0 : t = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination r - f - fa - fb
  have s1 : s = 1 := by linear_combination f - t0
  have sep : z ≠ w := by
    intro e
    have e2 : (z - 1) ^ 2 = 0 := by
      linear_combination inv + z * e - CharTwo.add_self_eq_zero z + CharTwo.add_self_eq_zero (1 : F)
    exact diff (sub_eq_zero.mp (sq_eq_zero_iff.mp e2))
  have g := front s1
  have h := back (fa.trans s1)
  have bone : B = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr sep)
    linear_combination g - h
  exact ⟨t0,s1,by linear_combination g - z * bone,bone⟩

/-- Two independent moment equations on three values force the
two fourfold values to be inverse to one another after normalization.
The common factor c absorbs the Vandermonde product. -/
theorem three_value_product (a b c : F) (ne : a ≠ b)
    (f : c * (a + b + a * b) = (a + b) ^ 2)
    (r : c * (1 + a + b) * (a * b) = (a + b) ^ 2) :
    a * b = 1 := by
  have n : a + b ≠ 0 := by
    intro h
    exact ne (by linear_combination h - CharTwo.add_self_eq_zero b)
  have c0 : c ≠ 0 := by
    intro e
    rw [e,zero_mul] at f
    exact pow_ne_zero 2 n f.symm
  apply mul_left_cancel₀ (mul_ne_zero c0 n)
  linear_combination r - f

/-- Additivity of the reciprocal trace cannot hold at three distinct
nonzero coordinates. The input equality has denominators cleared. -/
theorem no_three_coordinates (x y : F) (ne : x ≠ y)
    (nx : x ≠ 1) (ny : y ≠ 1)
    (add : x ^ 2 + y ^ 2 = (x ^ 2 + 1) * y + (y ^ 2 + 1) * x) :
    False := by
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr nx) (sub_ne_zero.mpr ny))
    (sub_ne_zero.mpr ne)
  have h : (x - 1) * (y - 1) * (x + y) = 0 := by linear_combination -add - CharTwo.add_self_eq_zero (x * y)
  linear_combination h - (x - 1) * (y - 1) * CharTwo.add_self_eq_zero y

end Sic4.Dyadic
