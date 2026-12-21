import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Weight bookkeeping for the proper three-part core at height two. -/
namespace Sic4.Dyadic

open Matrix

/-- At height two, none of the three triangles containing an exterior
point can attain height two. The three weights must be 0,1,1 in some order. -/
theorem exterior_heights (u v w : ℤ)
    (hu : u < 2) (hv : v < 2) (hw : w < 2) (s : u + v + w = 2) :
    (u = 0 ∧ v = 1 ∧ w = 1) ∨ (u = 1 ∧ v = 0 ∧ w = 1) ∨
    (u = 1 ∧ v = 1 ∧ w = 0) := by omega

/-- In order A,B,C,x choose the missing side AB, and take x to A,B,C
of weights 0,1,0. Subtract the column weights 1,1,0,0. The output is
the resulting matrix of weights, including its diagonal. -/
theorem missing_ab_weights (a b c : ℤ)
    (u : 0 + a - 1 = 0) (v : 1 + b - 0 = 1) (w : 0 + c - 0 = 1) :
    a = 1 ∧ b = 0 ∧ c = 1 ∧
    ∀ i j : Fin 4,
      !![0,a,-c,0; -a,0,b,-1; c,-b,0,0; 0,1,0,0] i j -
        ![1,1,0,0] j =
      (!![-1,0,-1,0; -2,-1,0,-1; 0,-1,0,0; -1,0,0,0] : Matrix (Fin 4) (Fin 4) ℤ) i j := by
  have ha : a = 1 := by omega
  have hb : b = 0 := by omega
  have hc : c = 1 := by omega
  refine ⟨ha,hb,hc,?_⟩
  subst a b c
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end Sic4.Dyadic
