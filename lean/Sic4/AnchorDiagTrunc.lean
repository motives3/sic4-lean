import Sic4.AnchorDiagInputs

/-! Rounding the exact diagonal coefficients. The square root is replaced
by its 80-bit integer truncation before performing the two products. -/
namespace Sic4.Anchor.Data

open Round Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620
set_option Elab.async false

def q80 (p : ℕ) : ℤ := (Nat.sqrt (p * 2^160) : ℕ)

def diagTerm (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539)
    (r s : Fin (size b)) : ℤ :=
  let T := rationalRows b r s
  Pivots.Y b r i * Pivots.Y b s i * 2^(Pivots.shift b r + Pivots.shift b s) *
    q80 T.rad * ((4320 / T.den : ℕ) : ℤ) * T.dot parameter a

def diagNumerator (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539) : ℤ :=
  ∑ r, ∑ s, diagTerm b i a r s

theorem rad_cases (b : Fin 12) (i j : Fin (size b)) :
    (rationalRows b i j).rad = 1 ∨ (rationalRows b i j).rad = 5 := by
  simp only [rationalRows,decode]
  split <;> simp

theorem q80_error (p : ℕ) : |(q80 p : ℝ) / 2^80 - Real.sqrt p| ≤ 1 / 2^80 := by
  have h := sqrt_div_bound p (2^80) 1 (by decide)
  rw [show (2^80 : ℕ)^2 = 2^160 by decide +kernel,Nat.div_one,Nat.cast_one,div_one,
    Nat.cast_pow,Nat.cast_ofNat] at h
  unfold q80
  rw [Int.cast_natCast,abs_sub_comm, ← mul_div_cancel_right₀ (Real.sqrt p) (by positivity : (2:ℝ)^80 ≠ 0),
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2 : ℝ)^80)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem exactRows_abs (b : Fin 12) (r s : Fin (size b)) (a : Fin 539) :
    |exactRows b r s a| ≤ 350 := by
  have e : exactRows b r s a ^ 2 ≤ sqNorm (exactRows b r s) :=
    single_le_sum (f := fun t => exactRows b r s t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  have f : sqNorm (exactRows b r s) ≤ ∑ j, sqNorm (exactRows b r j) :=
    single_le_sum (f := fun j => sqNorm (exactRows b r j))
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ s)
  have g : (∑ j, sqNorm (exactRows b r j)) ≤ tensor (exactRows b) :=
    single_le_sum (f := fun i => ∑ j, sqNorm (exactRows b i j))
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ r)
  have h : ∀ c, specificBound c ≤ 350 := by decide +kernel
  have h' : (specificBound b : ℝ) ≤ 350 := by exact_mod_cast h b
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact (((e.trans f).trans g).trans (exact_tensor_bound b)).trans
    (pow_le_pow_left₀ (by positivity) h' _)

private theorem y_abs (b : Fin 12) (r : Fin (size b)) (i : Fin (Pivots.extra b)) :
    |mat40 (Pivots.Y b) r i| ≤ 1 := by
  have hu : |(Pivots.Y b r i : ℝ)| ≤ 2^40 := by
    exact_mod_cast (Pivots.payload b).Y_bound r i
  rw [mat40,val40,abs_div,abs_of_pos (by positivity : 0 < (2 : ℝ)^40),
    div_le_iff₀ (by positivity),one_mul]
  exact hu

private noncomputable def factorRow (b : Fin 12) (r s : Fin (size b)) (a : Fin 539) : ℝ :=
  (2:ℝ)^(Pivots.shift b r + Pivots.shift b s) *
    (((rationalRows b r s).dot parameter a : ℝ) / 2^96) / (rationalRows b r s).den

private theorem factor_exact (b : Fin 12) (r s : Fin (size b)) (a : Fin 539) :
    exactRows b r s a = factorRow b r s a * Real.sqrt (rationalRows b r s).rad := by
  have e : (fun l => (parameter l a : ℝ) / 2^96) =
      change parameter (Pi.single a 1) := funext fun l => (change_single parameter a l).symm
  rw [exactRows,e,Row.eval_single,diagonalScale,diagonalScale,factorRow,pow_add]
  simp only [Int.cast_pow,Int.cast_ofNat]
  ring

private theorem factor_abs (b : Fin 12) (r s : Fin (size b)) (a : Fin 539) :
    |factorRow b r s a| ≤ 350 := by
  have p : 1 ≤ Real.sqrt (rationalRows b r s).rad := by
    rcases rad_cases b r s with h | h <;> rw [h, Real.le_sqrt (by norm_num) (by positivity)] <;>
      norm_num
  have z := exactRows_abs b r s a
  rw [factor_exact,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at z
  exact (le_mul_of_one_le_right (abs_nonneg _) p).trans z

private theorem factor_int (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539)
    (r s : Fin (size b)) :
    (diagTerm b i a r s : ℝ) / (4320*2^256) =
      mat40 (Pivots.Y b) r i * mat40 (Pivots.Y b) s i *
        factorRow b r s a * ((q80 (rationalRows b r s).rad : ℝ) / 2^80) := by
  have e : ((rationalRows b r s).den : ℝ) * ((4320 / (rationalRows b r s).den : ℕ) : ℝ) =
      4320 := by exact_mod_cast Nat.mul_div_cancel' (den_divides b r s)
  have d : ((rationalRows b r s).den : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (positive_den b r s)).ne'
  simp only [diagTerm,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    factorRow,mat40,val40]
  field_simp
  rw [← e]
  ring

private theorem term_error (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539)
    (r s : Fin (size b)) :
    |(diagTerm b i a r s : ℝ) / (4320*2^256) -
      mat40 (Pivots.Y b) r i * mat40 (Pivots.Y b) s i * exactRows b r s a| ≤ 350 / 2^80 := by
  rw [factor_int,factor_exact,← mul_assoc,← mul_sub,abs_mul,abs_mul,abs_mul]
  have h := mul_le_mul (y_abs b r i) (y_abs b s i) (abs_nonneg _) zero_le_one
  have g := mul_le_mul h (factor_abs b r s a) (abs_nonneg _) (by norm_num)
  exact (mul_le_mul g (q80_error _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem diagonal_sum (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539) :
    compress (mat40 (Pivots.Y b)) (exactRows b) i i a =
      ∑ r, ∑ s, mat40 (Pivots.Y b) r i * mat40 (Pivots.Y b) s i * exactRows b r s a := by
  simp only [compress,applyT,Round.flip,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The aggregate loss from truncating the root on this diagonal uses
the two bounds on individual entries and the number of row pairs. -/
theorem diag_root_error (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539) :
    |(diagNumerator b i a : ℝ) / (4320*2^256) -
      compress (mat40 (Pivots.Y b)) (exactRows b) i i a| ≤ 1 / 2^33 := by
  simp only [diagonal_sum,diagNumerator,Int.cast_sum,sum_div,← sum_sub_distrib]
  calc
    _ ≤ ∑ _r : Fin (size b), ∑ _s : Fin (size b), (350:ℝ) / 2^80 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => term_error b i a r s)
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← mul_assoc]
      have h : (size b : ℝ) ≤ 242 := by exact_mod_cast sizes b
      exact (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) h)
        (by positivity : 0 ≤ (350:ℝ) / 2^80)).trans (by norm_num)

private theorem divide_bound (u m : ℤ)
    (h : |u - m * (4320 * 2^224)| ≤ 4320 * 2^223) :
    |(m : ℝ) / 2^32 - (u : ℝ) / (4320*2^256)| ≤ 1 / 2^33 := by
  have q : |(u : ℝ) - (m : ℝ) * (4320 * 2^224)| ≤ 4320 * 2^223 := by
    exact_mod_cast h
  rw [abs_sub_comm,
    show (u : ℝ) / (4320*2^256) - (m : ℝ) / 2^32 =
      ((u : ℝ) - (m : ℝ) * (4320 * 2^224)) / (4320*2^256) by ring,
    abs_div,abs_of_pos (by positivity : (0:ℝ) < 4320*2^256)]
  exact (div_le_div_of_nonneg_right q (by positivity : (0:ℝ) ≤ 4320*2^256)).trans_eq (by norm_num)

/-- A single cleared integer comparison certifies the required diagonal
entry at denominator 2^32. -/
theorem diag_trunc (b : Fin 12) (i : Fin (Pivots.extra b)) (a : Fin 539) (m : ℤ)
    (h : |diagNumerator b i a - m * (4320 * 2^224)| ≤ 4320 * 2^223) :
    |(m : ℝ) / 2^32 - compress (mat40 (Pivots.Y b)) (exactRows b) i i a| ≤ 1 / 2^31 := by
  exact (abs_sub_le _ ((diagNumerator b i a : ℝ) / (4320*2^256)) _).trans
    ((add_le_add (divide_bound _ _ h) (diag_root_error b i a)).trans (by norm_num))

end Sic4.Anchor.Data
