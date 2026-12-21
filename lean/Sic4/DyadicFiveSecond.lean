import Sic4.DyadicFiveWedge
import Sic4.DyadicFiveData
import Mathlib.Tactic.LinearCombination

/-! The second quotient at a nonzero pair on five labels. -/
namespace Sic4.Dyadic

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2:R)] [Field F] [CharP F 2]

/-- A nonzero alternating reduction with binary second direction cannot
have all bordered minors at its pivot divisible by four. The binary
coordinate of the first pivot label is unrestricted. -/
theorem five_second (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (G : Fin 5 → Fin 5 → R) (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2*G i j*G j i = 2)
    (p z : Fin 5 → F) (bin : ∀ i, z i ^ 2 = z i)
    (red : ∀ i j, φ (G i j) = p i*z j + z i*p j)
    (r s : Fin 5) (nr : p r ≠ 0) (zs : z s = 1) (ps : p s = 0)
    (div : ∀ i j, (4:R) ∣ minor₃ G r s i j) : False := by
  let d := G r r * G s s - G r s * G s r
  let e := G r s
  let U (i) := G i s
  let V (i) := G i r
  let A (j) := G r r * G s j - G s r * G r j
  let B (j) := G s s * G r j - G r s * G s j
  have two : φ 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring, map_add, map_one, CharTwo.add_self_eq_zero]
  have neg (x : F) : -x = x := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)
  have dn : φ d ≠ 0 := by
    dsimp only [d]
    rw [map_sub, map_mul, map_mul, diag, diag, two, zero_mul, zero_sub, neg]
    simp [red, ps, zs, nr]
  have up (i) : φ (U i) = p i := by simp [U, red, ps, zs]
  have vz (i) : φ (V i) = p i * z r + z i * p r := red i r
  have swap (i j) : φ (G i j) = φ (G j i) := by rw [red, red]; ring
  have a0 (i) : φ (A i - e * V i) = 0 := by
    dsimp only [A, e, V]
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, diag, two, zero_mul,
      zero_sub, neg, swap s r, swap r i, sub_self]
  have b0 (i) : φ (B i + e * U i) = 0 := by
    dsimp only [B, e, U]
    rw [map_add, map_sub, map_mul, map_mul, map_mul, diag, two, zero_mul,
      zero_sub, swap s i, neg_add_cancel]
  choose a ha using fun i => ker _ (a0 i)
  choose b hb using fun i => ker _ (b0 i)
  choose w hw using div
  have form (i j) : d * G i j = 4 * w i j +
      U i * (e * V j + 2 * a j) + V i * (-e * U j + 2 * b j) := by
    have border : d * G i j = minor₃ G r s i j + U i * A j + V i * B j := by
      simp [minor₃, Matrix.det_fin_three, d, U, V, A, B]
      ring
    linear_combination border + hw i j + U i * ha j + V i * hb j
  apply five_trace p z (fun i => (φ (a i) + z r * φ (b i)) / φ d)
    (fun i => p r * φ (b i) / φ d) bin
  · intro i
    have ex : d = 2 * w i i + U i * a i + V i * b i := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
      linear_combination form i i - d * diag i
    have ep := congrArg φ ex
    simp only [map_add, map_mul, two, zero_mul, zero_add, up, vz] at ep
    field_simp
    linear_combination -ep
  · intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      simp only [mul_comm (p i), mul_comm (z i), CharTwo.add_self_eq_zero,
        zero_add]
    have ex : d * (1 - G i j * G j i) = 2 * w i j + 2 * w j i +
        U i * a j + U j * a i + V i * b j + V j * b i := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
      linear_combination form i j + form j i - d * opp i j h
    have corr : φ (1 - G i j * G j i) = 1 + (p i ^ 2 * z j + z i * p j ^ 2) := by
      rw [map_sub, map_one, map_mul, swap j i, ← sq, red, add_sq, mul_pow, mul_pow,
        bin i, bin j, CharTwo.two_eq_zero (R := F), zero_mul, zero_mul, add_zero, sub_eq_add_neg, neg]
    have ep := congrArg φ ex
    simp only [map_add, map_mul, two, zero_mul, zero_add, corr, up, vz] at ep
    rw [if_neg h]
    field_simp
    linear_combination -ep + φ d * CharTwo.add_self_eq_zero (p i ^ 2 * z j + z i * p j ^ 2)

end Sic4.Dyadic
