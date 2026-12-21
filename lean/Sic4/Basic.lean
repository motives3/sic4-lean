import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Four-dimensional complex SICs. Only normalization and the pairwise angles
are assumed. All spans, coordinates and traces below are over the complex numbers. -/

noncomputable section
namespace Sic4

open Matrix
open scoped Matrix

abbrev Label := Fin 16
abbrev Vec := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The first argument is conjugate linear. -/
def overlap (x y : Vec) : ℂ := star x ⬝ᵥ y

/-- Unit representatives of sixteen equiangular complex lines in dimension four. -/
structure SIC where
  v : Label → Vec
  unit : ∀ i, overlap (v i) (v i) = 1
  angle : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = 1 / 5

namespace SIC

variable (S : SIC)

/-- Phase-independent data for the line with label i. -/
def P (i : Label) : Mat := vecMulVec (S.v i) (star (S.v i))

@[simp] theorem tr_P (i : Label) : (S.P i).trace = 1 := by
  rw [P, trace_vecMulVec, dotProduct_comm]
  exact S.unit i

@[simp] theorem P_hermitian (i : Label) : (S.P i)ᴴ = S.P i := by
  ext a b
  simp [P, conjTranspose_apply, vecMulVec_apply, mul_comm]

@[simp] theorem P_idem (i : Label) : S.P i * S.P i = S.P i := by
  have h : star (S.v i) ⬝ᵥ S.v i = 1 := S.unit i
  rw [P, vecMulVec_mul_vecMulVec, h, one_smul]

theorem sandwich (i : Label) (A : Mat) :
    S.P i * A * S.P i = (S.P i * A).trace • S.P i := by
  rw [P, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    trace_vecMulVec, dotProduct_comm (S.v i)]

theorem tr_pair (i j : Label) :
    (S.P i * S.P j).trace = if i = j then 1 else 1 / 5 := by
  split
  · subst j
    rw [P_idem, tr_P]
  · rename_i h
    rw [P, P, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (S.v i), star_dotProduct (S.v j) (S.v i),
      Complex.star_def, Complex.mul_conj]
    change (Complex.normSq (overlap (S.v i) (S.v j)) : ℂ) = _
    rw [S.angle i j h]
    norm_num

theorem tr_combination (c : Label → ℂ) :
    (∑ i, c i • S.P i).trace = ∑ i, c i := by
  simp only [trace_sum, trace_smul, tr_P, smul_eq_mul, mul_one]

theorem tr_combination_pair (c : Label → ℂ) (j : Label) :
    ((∑ i, c i • S.P i) * S.P j).trace = (∑ i, c i) / 5 + 4 / 5 * c j := by
  have pair (i : Label) :
      c i * (S.P i * S.P j).trace = c i / 5 + (if i = j then 4 / 5 * c i else 0) := by
    rw [tr_pair]
    split <;> ring
  simp only [Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, pair,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_div]

theorem independent : LinearIndependent ℂ S.P := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h := S.tr_combination_pair c j
  rw [hc, zero_mul, trace_zero, ← S.tr_combination c, hc, trace_zero] at h
  linear_combination -5 / 4 * h

/-- The line projectors form a basis of the entire complex matrix space. -/
def basis : Module.Basis Label ℂ Mat :=
  basisOfLinearIndependentOfCardEqFinrank S.independent (by
    simp [Label, Mat, Module.finrank_matrix])

theorem expansion (A : Mat) : ∃ c : Label → ℂ, ∑ i, c i • S.P i = A := by
  refine ⟨fun i => S.basis.repr A i, ?_⟩
  have b : ⇑S.basis = S.P := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  simpa only [b] using S.basis.sum_repr A

theorem coordinates (A : Mat) :
    (∑ i, ((5 * (A * S.P i).trace - A.trace) / 4) • S.P i) = A := by
  obtain ⟨c, rfl⟩ := S.expansion A
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr_combination_pair, tr_combination]
  congr 1
  ring

/-- Tightness is deduced from the angles. -/
theorem tight : (∑ i, S.P i) = (4 : ℂ) • (1 : Mat) := by
  have h := S.coordinates ((4 : ℂ) • (1 : Mat))
  have coef (i : Label) :
      (5 * (((4 : ℂ) • (1 : Mat)) * S.P i).trace -
        ((4 : ℂ) • (1 : Mat)).trace) / 4 = 1 := by
    norm_num [smul_mul_assoc, trace_one]
  simpa only [coef, one_smul] using h

end SIC
end Sic4
