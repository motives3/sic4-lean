import Sic4.AnchorScaleSpecific

/-! Exact input norms for the twelve compressed blocks. The norm is taken
before fixed-point rounding. Common factors are cleared in the integers. -/
noncomputable section
namespace Sic4.Anchor.Data

open Round Finset

set_option maxHeartbeats 1500000

def exactRows (b : Fin 12) (i j : Fin (size b)) (a : Fin 539) : ℝ :=
  (diagonalScale Pivots.shift b i : ℝ) * (diagonalScale Pivots.shift b j : ℝ) *
    (rationalRows b i j).eval (fun l => (parameter l a : ℝ) / 2^96)

theorem exactRows_entry (b : Fin 12) (i j : Fin (size b)) (a : Fin 539) :
    exactRows b i j a = scaledEntry (fun b i => (diagonalScale Pivots.shift b i : ℝ))
      (rowMap rationalRows) (change parameter) b i j a := by
  have e : (fun l => (parameter l a : ℝ) / 2^96) =
      change parameter (Pi.single a 1) := funext fun l => (change_single parameter a l).symm
  rw [exactRows, e, scaledEntry,mul_right_comm]
  rfl

private theorem clearFactors (d p s t : ℕ) (m : ℤ)
    (hd : 0 < d) (dvd : d ∣ 4320) :
    ((2 : ℝ)^s * 2^t * (Real.sqrt p * ((m : ℝ) / 2^96) / d))^2 * 4320^2 * 2^192 =
      p * (4 : ℝ)^(s+t) * ((4320 / d : ℕ) : ℝ)^2 * (m : ℝ)^2 := by
  have e : (d : ℝ) * ((4320 / d : ℕ) : ℝ) = 4320 := by
    exact_mod_cast Nat.mul_div_cancel' dvd
  have dn : (d : ℝ) ≠ 0 := by positivity
  have p4 : (4 : ℝ)^(s+t) = (2^s * 2^t)^2 := by
    rw [← pow_add,← pow_mul,mul_comm (s+t),pow_mul]
    norm_num
  rw [p4,← e]
  simp only [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  field_simp

theorem exactRows_sq (b : Fin 12) (i j : Fin (size b)) :
    sqNorm (exactRows b i j) * 4320^2 * 2^192 = (scaleTerm b i j : ℝ) := by
  simp only [scaleTerm,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,
    sqNorm,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have e : (fun l => (parameter l a : ℝ) / 2^96) =
      change parameter (Pi.single a 1) := funext fun l => (change_single parameter a l).symm
  rw [exactRows,e,Row.eval_single,diagonalScale,diagonalScale]
  simp only [Int.cast_pow,Int.cast_ofNat]
  exact clearFactors _ _ _ _ _ (positive_den b i j) (den_divides b i j)

theorem exact_norm (b : Fin 12)
    (h : ∀ t : Fin 16384, scaleValue t ≤ (v t.val : ℤ)) :
    tensor (exactRows b) ≤ (specificBound b : ℝ)^2 := by
  have u : tensor (exactRows b) * 4320^2 * 2^192 =
      ((∑ i, ∑ j, scaleTerm b i j : ℤ) : ℝ) := by
    simp only [tensor,sum_mul,exactRows_sq,Int.cast_sum]
  have v : tensor (exactRows b) * 4320^2 * 2^192 ≤ (specificBound b : ℝ)^2 * 4320^2 * 2^192 := by
    rw [u]
    exact_mod_cast row_group_bound h b
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right v (by positivity)) (by positivity)

end Sic4.Anchor.Data
