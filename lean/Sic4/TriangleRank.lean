import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-! Algebra used in the triangle rank argument. -/
namespace Sic4.Triangles

/-- Anticommuting with a projection kills its image on both sides. -/
theorem projection_zero {R : Type*} [Ring R]
    (two : ∀ a : R, a + a = 0 → a = 0)
    {P Z : R} (hp : P * P = P) (h : Z * P + P * Z = 0) :
    Z * P = 0 ∧ P * Z = 0 := by
  have hr := congrArg (fun t => t * P) h
  have hl := congrArg (fun t => P * t) h
  simp only [add_mul, mul_add, mul_assoc, hp, zero_mul, mul_zero] at hr hl
  have hl' : P * (Z * P) + P * Z = 0 := by
    rw [← mul_assoc P P Z, hp] at hl
    exact hl
  have hh : Z * P = P * (Z * P) := add_right_cancel (h.trans hl'.symm)
  rw [← hh] at hr
  have hz := two _ hr
  exact ⟨hz, by simpa only [hz, zero_add] using h⟩

variable {K : Type*} [Field K]

/-- After quadratic spanning has extended the wedge equation to all
rows, the matrix must be scalar. Here it suffices to test each basis
row and the sum of that row with a fixed basis row. -/
theorem scalar_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (a : I) (A : Matrix I I K)
    (he : ∀ (r : I → K) (i j : I), r i * Matrix.vecMul r A j =
      Matrix.vecMul r A i * r j) :
    ∀ i j, A i j = if i = j then A a a else 0 := by
  let e (i : I) : I → K := Pi.single i 1
  have row (i j : I) : Matrix.vecMul (e i) A j = A i j := by
    simp [e, Matrix.single_vecMul]
  have off (i j : I) (h : i ≠ j) : A i j = 0 := by
    have q := he (e i) i j
    rw [row, row] at q
    simpa [e, h, Ne.symm h] using q
  intro i j
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    by_cases h : i = a
    · rw [h]
    have q := he (e i + e a) i a
    rw [Matrix.add_vecMul, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      row, row, row, row, off i a h, off a i (Ne.symm h)] at q
    simpa [e, h, Ne.symm h] using q.symm
  · rw [if_neg hij, off i j hij]

end Sic4.Triangles
