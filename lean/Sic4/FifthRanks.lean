import Sic4.FifthSpectrum
import Sic4.TraceRank

/-! Spectral multiplicities of a fifth-order symmetry fixing one SIC line. -/

noncomputable section
namespace Sic4

open Finset Matrix

variable {W P : Mat} {z : ℂ}

private theorem fifth_small (hz : z^5 = 1)
    (htW : ∀ t : ℕ, 0 < t → t < 5 → Complex.normSq (W^t).trace = 1)
    (j : ℕ) {n : ℕ} (ht : (fifthProj W z j).trace = n) : n ≤ 1 := by
  let T (t : ℕ) := z^(j*t) * (W^t).trace
  have hn : Complex.normSq z = 1 := by
    apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one (by decide : 5 ≠ 0)).mp
    rw [← map_pow, hz, map_one, one_pow]
  have hb (t : ℕ) (h : 0 < t) (h' : t < 5) : (T t).re ≤ 1 := by
    have hu : Complex.normSq (T t) = 1 := by
      dsimp [T]
      rw [Complex.normSq_mul, map_pow, hn, one_pow, htW t h h', mul_one]
    rw [Complex.normSq_apply] at hu
    nlinarith [sq_nonneg ((T t).im), sq_nonneg ((T t).re - 1)]
  have he : 5 * (n : ℂ) = ∑ t ∈ range 5, T t := by
    rw [← ht, fifthProj, trace_smul, smul_eq_mul, trace_sum]
    simp only [trace_smul, smul_eq_mul, T]
    ring
  have ht0 : T 0 = 4 := by norm_num [T, trace_one]
  rw [show (∑ t ∈ range 5, T t) = T 0 + T 1 + T 2 + T 3 + T 4 by
    simp [Finset.sum_range_succ], ht0] at he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re] at hr
  have hr' : 5 * (n : ℝ) = 4 + (T 1).re + (T 2).re + (T 3).re + (T 4).re := by
    convert hr using 1
    norm_num
  have hn2 : (n : ℝ) < 2 := by
    linarith [hb 1 (by decide) (by decide), hb 2 (by decide) (by decide),
      hb 3 (by decide) (by decide), hb 4 (by decide) (by decide)]
  have hn2' : n < 2 := by exact_mod_cast hn2
  omega

theorem fifth_zero_or_one (hW : W^5 = 1) (hz : z^5 = 1) (hn : z ≠ 1)
    (htW : ∀ t : ℕ, 0 < t → t < 5 → Complex.normSq (W^t).trace = 1)
    {j : ℕ} (hj : j < 5) : fifthProj W z j = 0 ∨ (fifthProj W z j).trace = 1 := by
  obtain ⟨n, ht, hzero⟩ := idem_trace _ ((fifthProj_mul hW hz hn hj hj).trans (if_pos rfl))
  have hs := fifth_small hz htW j ht
  by_cases he : n = 0
  · exact Or.inl (hzero he)
  · right
    rw [ht, show n = 1 by omega, Nat.cast_one]

private theorem fifth_first (hW : W^5 = 1) (hz : z^5 = 1) (hn : z ≠ 1)
    (wP : W * P = P) (pw : P * W = P) (hp : P * P = P) (ht : P.trace = 1)
    (htW : ∀ t : ℕ, 0 < t → t < 5 → Complex.normSq (W^t).trace = 1) :
    fifthProj W z 0 = P := by
  have hleft (n : ℕ) : W^n * P = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, wP, ih]
  have hright (n : ℕ) : P * W^n = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mul_assoc, pw, ih]
  have l : fifthProj W z 0 * P = P := by
    simp only [fifthProj, Nat.zero_mul, pow_zero, one_smul,
      smul_mul_assoc, Finset.sum_mul, hleft, sum_const, card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have r : P * fifthProj W z 0 = P := by
    simp only [fifthProj, Nat.zero_mul, pow_zero, one_smul,
      mul_smul_comm, Finset.mul_sum, hright, sum_const, card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hE : (fifthProj W z 0).trace = 1 := by
    rcases fifth_zero_or_one hW hz hn htW (by decide : 0 < 5) with h | h
    · rw [h, zero_mul] at l
      rw [← l, trace_zero] at ht
      exact (zero_ne_one ht).elim
    · exact h
  have hi : (fifthProj W z 0 - P) * (fifthProj W z 0 - P) = fifthProj W z 0 - P := by
    rw [sub_mul, mul_sub, mul_sub, l, r, hp,
        fifthProj_mul hW hz hn (by decide) (by decide), if_pos rfl, sub_self, sub_zero]
  obtain ⟨n, ht', hzero⟩ := idem_trace _ hi
  rw [trace_sub, hE, ht, sub_self] at ht'
  exact sub_eq_zero.mp (hzero (by exact_mod_cast ht'.symm))

private theorem fifth_trace_total (W : Mat) (hz : z^5 = 1) (hn : z ≠ 1) :
    (fifthProj W z 0).trace + (fifthProj W z 1).trace + (fifthProj W z 2).trace +
      (fifthProj W z 3).trace + (fifthProj W z 4).trace = 4 := by
  have h := congrArg Matrix.trace (fifthProj_sum W hz hn)
  norm_num [trace_sum, sum_range_succ, trace_one] at h
  exact h

theorem fifth_missing (W P : Mat) (hW : W^5 = 1) (wP : W * P = P) (pw : P * W = P)
    (hp : P * P = P) (ht : P.trace = 1)
    (htW : ∀ t : ℕ, 0 < t → t < 5 → Complex.normSq (W^t).trace = 1) :
    ∃ z : ℂ, z^5 = 1 ∧ z ≠ 1 ∧ fifthProj W z 0 = P ∧ fifthProj W z 1 = 0 ∧
      (fifthProj W z 2).trace = 1 ∧ (fifthProj W z 3).trace = 1 := by
  obtain ⟨z, hz, hn⟩ := fifth_root_exists
  have hz0 := fifth_first hW hz hn wP pw hp ht htW
  have hole : ∃ j : ℕ, 0 < j ∧ j < 5 ∧ fifthProj W z j = 0 := by
    by_contra h
    have ht1 (j : ℕ) (hj : 0 < j) (hj' : j < 5) : (fifthProj W z j).trace = 1 :=
      (fifth_zero_or_one hW hz hn htW hj').resolve_left (fun h0 => h ⟨j, hj, hj', h0⟩)
    have hsum := fifth_trace_total W hz hn
    rw [hz0, ht, ht1 1 (by decide) (by decide), ht1 2 (by decide) (by decide),
      ht1 3 (by decide) (by decide), ht1 4 (by decide) (by decide)] at hsum
    norm_num at hsum
  obtain ⟨j, hj, hj', hhole⟩ := hole
  have hz' : (z^j)^5 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  have hn' : z^j ≠ 1 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [Ne, ← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime hz hn]
    omega
  have h0 := fifth_first hW hz' hn' wP pw hp ht htW
  have h1 : fifthProj W (z^j) 1 = 0 := by
    simpa only [fifthProj, one_mul, ← pow_mul] using hhole
  refine ⟨z^j, hz', hn', h0, h1, ?_⟩
  have hsum := fifth_trace_total W hz' hn'
  rw [h0, ht, h1, trace_zero] at hsum
  have tr (k : ℕ) (hk : k < 5) :
      (fifthProj W (z^j) k).trace = 0 ∨ (fifthProj W (z^j) k).trace = 1 := by
    rcases fifth_zero_or_one hW hz' hn' htW hk with h | h
    · exact Or.inl (by rw [h, trace_zero])
    · exact Or.inr h
  rcases tr 2 (by decide) with h2 | h2 <;>
    rcases tr 3 (by decide) with h3 | h3 <;>
    rcases tr 4 (by decide) with h4 | h4 <;>
    norm_num [h2, h3, h4] at hsum
  exact ⟨h2, h3⟩

end Sic4
