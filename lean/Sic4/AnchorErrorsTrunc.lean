import Sic4.AnchorErrorsLimbs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt

/-!
# Truncating a rational multiple of a square root

The largest stored scale for each query is shared by many entries.
An additional integer division recovers any smaller scale. We allow
an arbitrary extra factor rather than just powers of two.
-/

namespace Sic4.Anchor.Round

def cutScaled (p : ℕ) (m : ℤ) (d f : ℕ) : ℤ :=
  let n : ℤ := (Nat.sqrt (p * m.natAbs^2) / d / f : ℕ)
  if m < 0 then -n else n

theorem sqrt_div_bound (p n d : ℕ) (hd : 0 < d) :
    |Real.sqrt p * n / d - ((Nat.sqrt (p*n^2)/d : ℕ) : ℝ)| ≤ 1 := by
  let k := Nat.sqrt (p*n^2) / d
  have hh : (k*d)^2 ≤ p*n^2 := Nat.le_sqrt'.mp (Nat.div_mul_le_self (Nat.sqrt (p*n^2)) d)
  have he : p*n^2 < (d*(k+1))^2 := Nat.sqrt_lt'.mp (Nat.lt_mul_div_succ (Nat.sqrt (p*n^2)) hd)
  have sq : (Real.sqrt p * n)^2 = (p : ℝ) * n^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have l : (k : ℝ) * d ≤ Real.sqrt p * n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq]
    exact_mod_cast hh
  have r : Real.sqrt p * n ≤ (d : ℝ) * (k+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq]
    exact_mod_cast he.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have l' := (le_div_iff₀ hd').mpr l
  have r' := (div_le_iff₀ hd').mpr (r.trans_eq (mul_comm _ _))
  change |Real.sqrt p * n / d - (k : ℝ)| ≤ 1
  rw [abs_le]
  constructor <;> linarith only [l',r']

theorem cutScaled_bound (p : ℕ) (m : ℤ) (d f : ℕ) (hd : 0 < d) (hf : 0 < f) :
    |Real.sqrt p * m / (d*f : ℝ) / 2^40 - val40 (cutScaled p m d f)| ≤ 1/2^40 := by
  have bound := sqrt_div_bound p m.natAbs (d*f) (Nat.mul_pos hd hf)
  rw [Nat.cast_mul,← Nat.div_div_eq_div_mul] at bound
  rw [val40,← sub_div,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^40)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : (m.natAbs : ℝ) = |(m : ℝ)| := by
    rw [← Int.cast_abs, Int.cast_natAbs]
  rw [hm] at bound
  by_cases neg : m < 0
  · have neg' : (m : ℝ) < 0 := by exact_mod_cast neg
    rw [abs_of_neg neg',mul_neg,neg_div,sub_eq_add_neg,← neg_add,abs_neg] at bound
    simpa [cutScaled,neg,sub_neg_eq_add] using bound
  · have nonneg : 0 ≤ (m : ℝ) := by exact_mod_cast le_of_not_gt neg
    rw [abs_of_nonneg nonneg] at bound
    simpa [cutScaled,neg] using bound

end Sic4.Anchor.Round
