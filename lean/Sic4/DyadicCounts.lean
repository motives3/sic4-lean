import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two multiplicities and the sums of multiplicative first deviations. -/
namespace Sic4.Dyadic

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- On a dyadic edge with two distinct unit residues, the two first
moments and one square moment force equal multiplicities. Both sums of
logarithmic first deviations vanish on reduction. -/
theorem two_counts (φ : R →+* F) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (size : m + n = 16) (u v a b c d A B : R)
    (uv : u * v = 1) (diff : φ u ≠ 1)
    (one : (m : R) + 2 * a + u * ((n : R) + 2 * b) = 20)
    (rev : (m : R) + 2 * c + v * ((n : R) + 2 * d) = 20)
    (sq : (m : R) + 4 * a + 4 * A + u ^ 2 * ((n : R) + 4 * b + 4 * B) = 40)
    (ac : φ a = φ c) (bd : φ b = φ d)
    (aa : φ A = (φ a) ^ 2) (bb : φ B = (φ b) ^ 2) :
    m = 8 ∧ n = 8 ∧ φ a = 0 ∧ φ b = 0 := by
  have sizeR : (m : R) + (n : R) = 16 := by
    simpa using congrArg (fun n : ℕ => (n : R)) size
  have two : (2 : F) = 0 := by
    rw [show (2 : F) = 1 + 1 by ring, CharTwo.add_self_eq_zero]
  have sep : (φ u) ^ 2 ≠ 1 := by
    intro eq
    have e : (φ u - 1) ^ 2 = 0 := by
      linear_combination eq + (1 - φ u) * two
    exact diff (sub_eq_zero.mp (sq_eq_zero_iff.mp e))
  have distinct : φ u ≠ φ v := by
    intro same
    apply sep
    have eq : φ u * φ v = 1 := by rw [← map_mul, uv, map_one]
    rw [← same] at eq
    simpa [pow_two] using eq
  let t := u ^ 2 - 1
  let w := a + A + u ^ 2 * (b + B)
  have parity (k : ℕ) (h : φ (t * (k : R)) = 0) : 2 ∣ k := by
    have nz : φ t ≠ 0 := by
      simp only [t, map_sub, map_pow, map_one]
      exact sub_ne_zero.mpr sep
    rw [map_mul, map_natCast] at h
    exact (CharP.cast_eq_zero_iff F 2 k).mp ((mul_eq_zero.mp h).resolve_left nz)
  have square : t * (n : R) = 2 * (12 - 2 * w) := by
    dsimp [t,w]
    linear_combination sq - sizeR
  obtain ⟨k,hk⟩ := parity n (by rw [square, map_mul, map_ofNat, two, zero_mul])
  have nk : (n : R) = 2 * (k : R) := by
    simpa using congrArg (fun n : ℕ => (n : R)) hk
  have half : t * (k : R) = 2 * (6 - w) := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    rw [nk] at square
    linear_combination square
  obtain ⟨l,hl⟩ := parity k (by rw [half, map_mul, map_ofNat, two, zero_mul])
  have kl : (k : R) = 2 * (l : R) := by
    simpa using congrArg (fun n : ℕ => (n : R)) hl
  have nl : (n : R) = 4 * (l : R) := by rw [nk, kl]; ring
  have fwd : a + u * b = 2 * (1 - (u - 1) * (l : R)) := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination one - sizeR - (u - 1) * nl
  have back : c + v * d = 2 * (1 - (v - 1) * (l : R)) := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination rev - sizeR - (v - 1) * nl
  have f : φ a + φ u * φ b = 0 := by
    simpa [map_ofNat,two] using congrArg φ fwd
  have g : φ a + φ v * φ b = 0 := by
    simpa [map_ofNat,two,← ac,← bd] using congrArg φ back
  have bz : φ b = 0 := by
    have e : (φ u - φ v) * φ b = 0 := by linear_combination f - g
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr distinct)
  have az : φ a = 0 := by simpa [bz] using f
  have wz : φ w = 0 := by simp [w,aa,bb,az,bz]
  have quarter : t * (l : R) = 2 * 3 - w := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    rw [kl] at half
    linear_combination half
  have el : 2 ∣ l := parity l (by rw [quarter,map_sub,map_mul,map_ofNat,two,wz,zero_mul,sub_zero])
  exact ⟨by omega, by omega, az, bz⟩

end Sic4.Dyadic
