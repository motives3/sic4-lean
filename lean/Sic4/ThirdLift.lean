import Sic4.OrderBound

/-! Spectral constraints on the normalized order-three lift.
The averaging projection onto the fixed space has trace two. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

def thirdAverage (W : Mat) : Mat := (1/3 : ℂ) • ((1 : Mat) + W + W^2)

private theorem triple (A : Mat) : (3 : ℂ) • A = A + A + A := by
  rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

theorem third_idem {W : Mat} (per : W^3 = 1) :
    thirdAverage W * thirdAverage W = thirdAverage W := by
  have inv : W * thirdAverage W = thirdAverage W := by
    unfold thirdAverage
    rw [mul_smul_comm, Matrix.mul_add, Matrix.mul_add, mul_one, ← pow_succ' W 2,
      per, ← sq, add_comm _ (1 : Mat), add_assoc]
  have inv' : W^2 * thirdAverage W = thirdAverage W := by rw [sq, Matrix.mul_assoc, inv, inv]
  calc
    _ = (1/3 : ℂ) • (thirdAverage W + thirdAverage W + thirdAverage W) := by
      conv => lhs; lhs; unfold thirdAverage
      rw [smul_mul_assoc, Matrix.add_mul, Matrix.add_mul, one_mul, inv, inv']
    _ = _ := by
      rw [← triple, smul_smul]
      norm_num

variable (S : SIC) {σ : Equiv.Perm Label} {W : Mat}

private theorem third_no_simple (a : Label) (av : thirdAverage W = S.P a)
    (pa : W * S.P a = S.P a)
    (product : W.trace * (W^2).trace = 1)
    (moving : ∀ i, i ≠ a → (W * S.P i).trace * (W^2 * S.P i).trace = 1/5) :
    False := by
  have ht := congrArg Matrix.trace av
  rw [thirdAverage, trace_smul, smul_eq_mul, trace_add, trace_add, trace_one, S.tr_P] at ht
  norm_num at ht
  have diff : (W.trace - (W^2).trace)^2 = -3 := by
    have e : W.trace + (W^2).trace = -1 := by linear_combination 3 * ht
    linear_combination (W.trace + (W^2).trace - 1) * e - 4 * product
  have each (i : Label) : ∃ k : ℤ,
      (W * S.P i).trace - (W^2 * S.P i).trace = k * (4 * Complex.I / 5) := by
    by_cases h : i = a
    · subst i
      exact ⟨0, by rw [sq, Matrix.mul_assoc, pa, pa]; simp⟩
    have eq := congrArg (fun M : Mat => (M * S.P i).trace) av
    simp only [thirdAverage, smul_mul_assoc, Matrix.add_mul, one_mul,
      trace_smul, trace_add, smul_eq_mul, S.tr_P, S.tr_pair, if_neg (Ne.symm h)] at eq
    let A := (W * S.P i).trace
    let B := (W^2 * S.P i).trace
    have es : A + B = -2/5 := by
      dsimp [A, B]
      linear_combination 3 * eq
    have ab : A * B = 1/5 := moving i h
    have sqd : (A-B)^2 = (4 * Complex.I / 5)^2 := by
      linear_combination (A+B-2/5)*es - 4*ab - 16/25 * Complex.I_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqd with hp | hm
    · exact ⟨1, by rw [Int.cast_one, one_mul]; exact hp⟩
    · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one, neg_one_mul]; exact hm⟩
  choose k hk using each
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hk i)
  rw [Finset.sum_sub_distrib, S.sum_tr, S.sum_tr, ← Finset.sum_mul, ← Int.cast_sum] at total
  let n := ∑ i, k i
  have hn : (n : ℂ)^2 = 75 := by
    have ep : (n : ℂ)*Complex.I = 5 * (W.trace - (W^2).trace) := by
      dsimp [n]
      linear_combination -5/4 * total
    linear_combination (n : ℂ)^2 * Complex.I_sq -
      ((n : ℂ)*Complex.I + 5*(W.trace - (W^2).trace)) * ep - 25*diff
  have hn' : n^2 = (75 : ℤ) := by exact_mod_cast hn
  have low : -8 ≤ n := by nlinarith
  have high : n ≤ 8 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

theorem third_double (a : Label) (unit : Wᴴ * W = 1) (per : W^3 = 1)
    (pa : W * S.P a = S.P a) (ap : S.P a * W = S.P a)
    (product : W.trace * (W^2).trace = 1)
    (moving : ∀ i, i ≠ a → (W * S.P i).trace * (W^2 * S.P i).trace = 1/5) :
    (thirdAverage W).trace = 2 ∧ W.trace = 1 ∧ (W^2).trace = 1 := by
  have adj : Wᴴ = W^2 := by
    calc
      Wᴴ = Wᴴ * (W * W^2) := by rw [← pow_succ' W 2, per, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, unit, one_mul]
  have hn : Complex.normSq W.trace = 1 := by
    rw [← adj, trace_conjTranspose, Complex.star_def, Complex.mul_conj] at product
    exact_mod_cast product
  have hr : W.trace.re ≤ 1 := by
    rw [Complex.normSq_apply] at hn
    nlinarith [sq_nonneg W.trace.im, sq_nonneg (W.trace.re - 1)]
  have l : thirdAverage W * S.P a = S.P a := by
    rw [thirdAverage, smul_mul_assoc, Matrix.add_mul, Matrix.add_mul, one_mul, sq,
      Matrix.mul_assoc, pa, pa, ← triple, smul_smul]
    norm_num
  have r : S.P a * thirdAverage W = S.P a := by
    rw [thirdAverage, mul_smul_comm, Matrix.mul_add, Matrix.mul_add, mul_one, sq,
      ← Matrix.mul_assoc, ap, ap, ← triple, smul_smul]
    norm_num
  have hd : (thirdAverage W - S.P a) * (thirdAverage W - S.P a) =
      thirdAverage W - S.P a := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, third_idem per, l, r, S.P_idem,
      sub_self, sub_zero]
  obtain ⟨n, ht, hzero⟩ := idem_trace _ hd
  rw [trace_sub, S.tr_P] at ht
  have hs : W.trace + (W^2).trace = 3 * (n : ℂ) - 1 := by
    rw [thirdAverage, trace_smul, smul_eq_mul, trace_add, trace_add, trace_one] at ht
    norm_num at ht
    linear_combination 3*ht
  have hnr := congrArg Complex.re hs
  rw [← adj, trace_conjTranspose] at hnr
  norm_num [Complex.star_def] at hnr
  have hle : (n : ℝ) ≤ 1 := by linarith
  have hle' : n ≤ 1 := by exact_mod_cast hle
  have hne : n ≠ 0 := fun h =>
    S.third_no_simple a (sub_eq_zero.mp (hzero h)) pa product moving
  rw [show n = 1 by omega, Nat.cast_one] at ht hs
  have htr : W.trace = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination W.trace * hs - product
  exact ⟨by linear_combination ht, htr, by linear_combination hs - htr⟩

end Sic4.SIC
