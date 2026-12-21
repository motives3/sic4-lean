import Sic4.DyadicQuartet

/-! A nonzero middle sum in the four-cycle interpolation. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- A rank-one matrix complementary across the diagonal forces
both outer factors to have zero sum on three labels. -/
private theorem outer_sum (a b : Fin 3 → F)
    (off : ∀ i j, i ≠ j → a i * b j + a j * b i = 1) :
    (∑ i, a i) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one,
    show Fin.succ (1 : Fin 2) = 2 by rfl, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  linear_combination
    -(a 2) * off 0 1 (by decide) - (a 1) * off 0 2 (by decide)
    - (a 0) * off 1 2 (by decide)
    + CharTwo.add_self_eq_zero
        (a 0 * a 1 * b 2 + a 1 * a 2 * b 0 + a 2 * a 0 * b 1)

/-- In an integral three-coordinate interpolation, if reduction keeps
only the first and last factors, the middle column cannot sum to zero. -/
theorem middle_sum_ne (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (D X Y K : Matrix (Fin 3) (Fin 3) R)
    (diag : ∀ i, D i i = 1)
    (rev : ∀ i j, i ≠ j → D i j + D j i + 4 * D i j * D j i = 1)
    (fac : D = X * K * Y)
    (red : ∀ i j, φ (D i j) = φ (X i 0) * φ (Y 2 j))
    (ends : ∀ i j, φ (X i j) = φ (Y j i)) :
    (∑ i, φ (X i 1)) ≠ 0 := by
  have two : (2 : F) = 0 := by
    rw [show (2 : F) = 1 + 1 by ring, CharTwo.add_self_eq_zero]
  have four : (4 : F) = 0 := by
    rw [show (4 : F) = 2 * 2 by ring, two, zero_mul]
  let a := fun i => φ (X i 0)
  let b := fun i => φ (Y 2 i)
  have off : ∀ i j, i ≠ j → a i * b j + a j * b i = 1 := by
    intro i j hij
    simpa [map_add, map_mul, map_ofNat, red, four, a, b] using congrArg φ (rev i j hij)
  have first := outer_sum a b off
  have last : (∑ i, b i) = 0 := by
    apply outer_sum b a
    intro i j hij
    rw [mul_comm (b i), mul_comm (b j), add_comm]
    exact off i j hij
  intro mid
  have col : ∀ j, (∑ i, φ (X i j)) = 0 := by
    intro j
    fin_cases j
    · exact first
    · exact mid
    · simp_rw [ends]
      exact last
  have row : ∀ j, (2 : R) ∣ ∑ i, Y j i := by
    intro j
    apply ker
    rw [map_sum]
    simp_rw [← ends]
    exact col j
  have prod : ∀ j, (2 : R) ∣ ∑ i, (X * K) i j := by
    intro j
    apply ker
    simp_rw [Matrix.mul_apply, map_sum, map_mul]
    rw [sum_comm]
    simp_rw [← sum_mul, col, zero_mul, sum_const_zero]
  have row_sum (i : Fin 3) :
      (∑ j, (X * K * Y) i j) = ∑ k, (X * K) i k * ∑ j, Y k j := by
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [Finset.mul_sum]
  have all : (4 : R) ∣ ∑ i, ∑ j, D i j := by
    rw [fac]
    simp_rw [row_sum]
    rw [sum_comm]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← Finset.sum_mul, show (4 : R) = 2 * 2 by ring]
    exact mul_dvd_mul (prod k) (row k)
  have six := dvd_sub all (triple_sum_mod_four D diag rev)
  rw [sub_sub_cancel] at six
  obtain ⟨z,hz⟩ := six
  have eq : (3 : R) = 2 * z := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination hz
  have three : (3 : F) = 1 := by
    rw [show (3 : F) = 2 + 1 by ring, two, zero_add]
  have bad := congrArg φ eq
  simp [map_ofNat, three, two] at bad

end Sic4.Dyadic
