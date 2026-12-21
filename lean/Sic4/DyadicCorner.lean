import Sic4.DyadicNine

/-! The three-coordinate corner after row scaling at a four-cycle pivot. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- Dividing the corner by two and reducing its interpolation leaves the
outer product needed for the nonzero middle-column sum. -/
theorem corner_nonzero (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (G X Y P : Matrix (Fin 3) (Fin 3) R)
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2 * G i j * G j i = 2)
    (fac : G = (2 : R) • (X * (P * diagonal ![2,2,1]) * Y))
    (last : ∀ i : Fin 3, φ (P i 2) = if i = 0 then 1 else 0)
    (ends : ∀ i j, φ (X i j) = φ (Y j i)) :
    (∑ i, φ (X i 1)) ≠ 0 := by
  let K := P * diagonal ![2,2,1]
  let D := X * K * Y
  have entry (i j : Fin 3) : G i j = 2 * D i j := by
    rw [fac]
    rfl
  have d (i : Fin 3) : D i i = 1 := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    rw [← entry, diag, mul_one]
  have rev (i j : Fin 3) (ne : i ≠ j) :
      D i j + D j i + 4 * D i j * D j i = 1 := by
    have e := opp i j ne
    rw [entry, entry] at e
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination e
  have two : (2 : F) = 0 := by
    rw [show (2 : F) = 1 + 1 by ring, CharTwo.add_self_eq_zero]
  have k (i j : Fin 3) : φ (K i j) = if i = 0 ∧ j = 2 then 1 else 0 := by
    fin_cases j <;> simp [K, Matrix.mul_diagonal, map_ofNat, two, last]
  have red (i j : Fin 3) : φ (D i j) = φ (X i 0) * φ (Y 2 j) := by
    simp [D, Matrix.mul_apply, Fin.sum_univ_succ, k]
  exact middle_sum_ne φ ker D X Y K d rev rfl red ends

end Sic4.Dyadic
