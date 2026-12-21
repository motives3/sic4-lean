import Sic4.DyadicNine

/-! The sum obstruction for a seven-label interpolation with a deep central entry. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- A rank-one matrix complementary across the diagonal forces
both outer factors to have zero sum on three labels. -/
private theorem seven_outer_sum (a b : Fin 3 → F)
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

/-- The diagonal and opposite-entry constraints force a nonzero total
modulo four. A middle coefficient divisible by four precludes it. -/
theorem seven_sum_impossible (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (D X Y P : Matrix (Fin 3) (Fin 3) R)
    (diag : ∀ i, D i i = 1)
    (rev : ∀ i j, i ≠ j → D i j + D j i + 4 * D i j * D j i = 1)
    (fac : D = X * P * Y)
    (red : ∀ i j : Fin 3, φ (P i j) = if i = 0 ∧ j = 2 then 1 else 0)
    (ends : ∀ i j, φ (X i j) = φ (Y j i))
    (deep : (4 : R) ∣ P 1 1) : False := by
  have two : (2 : F) = 0 := by
    rw [show (2 : F) = 1 + 1 by ring, CharTwo.add_self_eq_zero]
  have four : (4 : F) = 0 := by
    rw [show (4 : F) = 2 * 2 by ring, two, zero_mul]
  let a := fun i => φ (X i 0)
  let b := fun i => φ (Y 2 i)
  have entry (i j : Fin 3) : φ (D i j) = a i * b j := by
    rw [fac]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, red, a, b]
  have off : ∀ i j, i ≠ j → a i * b j + a j * b i = 1 := by
    intro i j hij
    simpa [map_add, map_mul, map_ofNat, entry, four] using congrArg φ (rev i j hij)
  have first := seven_outer_sum a b off
  have last : (∑ i, b i) = 0 := by
    apply seven_outer_sum b a
    intro i j hij
    rw [mul_comm (b i), mul_comm (b j), add_comm]
    exact off i j hij
  have col (j : Fin 3) (hj : j ≠ 1) : (∑ i, φ (X i j)) = 0 := by
    fin_cases j
    · exact first
    · exact (hj rfl).elim
    · simp_rw [ends]
      exact last
  have left (j : Fin 3) (hj : j ≠ 1) : (2 : R) ∣ ∑ i, X i j := by
    apply ker
    rw [map_sum, col j hj]
  have right (j : Fin 3) (hj : j ≠ 1) : (2 : R) ∣ ∑ i, Y j i := by
    apply ker
    rw [map_sum]
    simp_rw [← ends]
    exact col j hj
  have term (u v : Fin 3) :
      (4 : R) ∣ ((∑ i, X i u) * P u v) * ∑ j, Y v j := by
    by_cases hu : u = 1
    · subst u
      by_cases hv : v = 1
      · subst v
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right deep _) _
      · have ep : (2 : R) ∣ P 1 v := ker _ (by simp [red])
        rw [show (4 : R) = 2 * 2 by ring]
        exact mul_dvd_mul (dvd_mul_of_dvd_right ep _) (right v hv)
    · rw [show (4 : R) = 2 * 2 by ring]
      by_cases hv : v = 1
      · subst v
        have ep : (2 : R) ∣ P u 1 := ker _ (by simp [red])
        exact dvd_mul_of_dvd_left (mul_dvd_mul (left u hu) ep) _
      · exact mul_dvd_mul (dvd_mul_of_dvd_left (left u hu) _) (right v hv)
  have row_sum (i : Fin 3) :
      (∑ j, (X * P * Y) i j) = ∑ k, (X * P) i k * ∑ j, Y k j := by
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [Finset.mul_sum]
  have col_sum (j : Fin 3) :
      (∑ i, (X * P) i j) = ∑ k, (∑ i, X i k) * P k j := by
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [Finset.sum_mul]
  have all : (4 : R) ∣ ∑ i, ∑ j, D i j := by
    rw [fac]
    simp_rw [row_sum]
    rw [sum_comm]
    refine Finset.dvd_sum fun v _ => ?_
    rw [← Finset.sum_mul, col_sum, Finset.sum_mul]
    exact Finset.dvd_sum fun u _ => term u v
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
