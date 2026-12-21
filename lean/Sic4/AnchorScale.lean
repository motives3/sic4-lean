import Sic4.AnchorLedger

/-! Bound the integer ceiling test directly by a sum of squares of exact
directional row numerators. The denominators all divide a common value.
No entry of a rounded matrix has to be constructed for this estimate. -/
namespace Sic4.Anchor.Data

open Round Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem floor_sq (p : ℕ) (m : ℤ) (d f : ℕ) :
    cutScaled p m d f ^ 2 * ((d : ℤ) * (f : ℤ)) ^ 2 ≤ p * m^2 := by
  let t := Nat.sqrt (p*m.natAbs^2)
  have h : t / d / f * (d*f) ≤ t := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have s : (t / d / f)^2 * (d*f)^2 ≤ p * m.natAbs^2 := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left h _).trans (Nat.sqrt_le' _)
  have u : ((t / d / f : ℕ) : ℤ)^2 * ((d : ℤ) * (f : ℤ))^2 ≤
      (p : ℤ) * (m.natAbs : ℤ)^2 := by exact_mod_cast s
  rw [Int.natCast_natAbs,sq_abs] at u
  unfold cutScaled
  split <;> simpa only [neg_sq] using u

private theorem scaled_sq (p : ℕ) (m : ℤ) (d s : ℕ) (hs : s ≤ 32)
    (hd : d ∣ 4320) :
    4320^2 * 2^112 * cutScaled p m (d * 2^(56-32)) (2^(32-s)) ^ 2 ≤
      p * (4 : ℤ)^s * ((4320 / d : ℕ) : ℤ)^2 * m^2 := by
  have t := floor_sq p m (d * 2^(56-32)) (2^(32-s))
  have g : (d : ℤ) * ((4320 / d : ℕ) : ℤ) = 4320 := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have d2 : (((d * 2^(56-32) : ℕ) : ℤ) * ((2^(32-s) : ℕ) : ℤ))^2 *
      (4^s * ((4320 / d : ℕ) : ℤ)^2) = 4320^2 * 2^112 := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4 : ℤ)^s = ((2 : ℤ)^s)^2 by rw [← pow_mul,mul_comm, pow_mul]; norm_num,
      ← mul_pow, ← mul_pow]
    have e : (2 : ℤ)^(56-32) * 2^(32-s) * 2^s = 2^56 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [show (d : ℤ) * 2^(56-32) * 2^(32-s) * (2^s * ((4320 / d : ℕ) : ℤ)) =
      ((d : ℤ) * ((4320 / d : ℕ) : ℤ)) * (2^(56-32) * 2^(32-s) * 2^s) by ring,
      e, g]
    norm_num
  rw [← d2]
  exact (by
    convert mul_le_mul_of_nonneg_right t
      (by positivity : 0 ≤ (4 : ℤ)^s * ((4320 / d : ℕ) : ℤ)^2) using 1 <;> ring)

private theorem ceil_sq (x : ℤ) : 2^56 * ceiling12 x ^ 2 ≤ 2*x^2 + 2*2^56 := by
  have h : 0 ≤ 2^28 * ceiling12 x ∧ 2^28 * ceiling12 x ≤ |x| + 2^28 := by
    unfold ceiling12
    have := abs_nonneg x
    norm_num
    omega
  have e := pow_le_pow_left₀ h.1 h.2 2
  have g := sq_nonneg (|x|-2^28)
  nlinarith only [e,g,sq_abs x]

private theorem one_entry (p : ℕ) (m : ℤ) (d s : ℕ) (hs : s ≤ 32)
    (hd : d ∣ 4320) :
    4320^2 * 2^168 * ceiling12 (cutScaled p m (d * 2^(56-32)) (2^(32-s))) ^ 2 ≤
      2 * ((p : ℤ) * 4^s * ((4320 / d : ℕ) : ℤ)^2 * m^2) + 2 * (4320^2 * 2^168) := by
  have u := scaled_sq p m d s hs hd
  have v := ceil_sq (cutScaled p m (d * 2^(56-32)) (2^(32-s)))
  linarith only [u,v]

def scaleTerm (b : Fin 12) (i j : Fin (size b)) : ℤ :=
  let r := rationalRows b i j
  (r.rad : ℤ) * 4^(Pivots.shift b i + Pivots.shift b j) *
    ((4320 / r.den : ℕ) : ℤ)^2 * ∑ a, (r.dot parameter a)^2

theorem scale_of_bound (b : Fin 12) (dvd : ∀ i j, (rationalRows b i j).den ∣ 4320)
    (h : (∑ i, ∑ j, scaleTerm b i j) ≤ 350^2 * 4320^2 * 2^192) :
    estimate (fixedInput b) ≤ (512 * 2^12)^2 := by
  have v : 4320^2 * 2^168 * estimate (fixedInput b) ≤
      2 * (∑ i, ∑ j, scaleTerm b i j) +
      (∑ _i : Fin (size b), ∑ _j : Fin (size b), ∑ _a : Fin 539, (2:ℤ) * (4320^2 * 2^168)) := by
    simp only [scaleTerm,estimate,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
    exact one_entry (rationalRows b i j).rad ((rationalRows b i j).dot parameter a)
      (rationalRows b i j).den _ (Nat.add_le_add (shift_le b i) (shift_le b j)) (dvd i j)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat] at v
  have sz : (size b : ℤ) ≤ 242 := by exact_mod_cast sizes b
  have sq := mul_self_le_mul_self (Int.natCast_nonneg (size b)) sz
  linarith only [sq,h,v]

end Sic4.Anchor.Data
