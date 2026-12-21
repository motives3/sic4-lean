import Sic4.DyadicHalfData
import Sic4.DyadicInterpolate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The three-label Schur pivot for the obstruction at cycle mean one half. -/
namespace Sic4.Dyadic
open Matrix

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K]

/-- After elimination at the mark and row scaling, the pivot admits
an integral inverse whose last column reduces to the first coordinate vector. -/
theorem half_pivot {φ : R →+* F} {f : R →+* K} {T : Matrix (Fin 16) (Fin 16) K}
    {q : R} (h : HalfData φ f T q) (units : ∀ x, φ x ≠ 0 → IsUnit x) :
    ∃ P : Matrix (Fin 3) (Fin 3) R,
      ((Matrix.of fun i j : Fin 3 => f (![2,2,1] i) * (f q * T (h.z i) (h.z j) - 1)) *
        P.map f = 1) ∧ (∀ i : Fin 3, φ (P i 2) = if i = 0 then 1 else 0) := by
  choose y fy ry using h.pivot
  let L : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => q * y i j - ![2,2,1] i
  have negone : -(1 : F) = 1 := neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero _)
  have red : L.map φ = !![0,h.u,h.t; 0,0,h.v; 1,1,0] := by
    ext i j
    simp only [Matrix.map_apply, L, Matrix.of_apply, map_sub, map_mul, h.unity, ry, one_mul]
    fin_cases i <;> fin_cases j <;> simp [map_ofNat, CharTwo.two_eq_zero, negone]
  have det : ((L.map φ).submatrix id id).det ≠ 0 := by
    change (L.map φ).det ≠ 0
    rw [red, Matrix.det_fin_three]
    simp [h.nu, h.nv]
  obtain ⟨P, right⟩ := lift_pivot φ units L id det
  change L * P = 1 at right
  refine ⟨P, ?_, ?_⟩
  · have eq : L.map f = Matrix.of fun i j : Fin 3 =>
          f (![2,2,1] i) * (f q * T (h.z i) (h.z j) - 1) := by
      ext i j
      simp only [Matrix.map_apply, L, Matrix.of_apply, map_sub, map_mul, fy]
      ring
    rw [← eq, ← Matrix.map_mul, right, Matrix.map_one _ (map_zero f) (map_one f)]
  · have left : P * L = 1 := Matrix.mul_eq_one_comm.mp right
    have inv : P.map φ * L.map φ = 1 := by
      rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero φ) (map_one φ)]
    rw [red] at inv
    intro i
    have first := congrArg (fun M : Matrix (Fin 3) (Fin 3) F => M i 0) inv
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using first

end Sic4.Dyadic
