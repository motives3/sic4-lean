import Sic4.Triple
import Sic4.ReciprocalRank
import Mathlib.Tactic.FieldSimp

/-! A chart for complex rank-four shapes, and its relation to the physical quotient.
Finiteness of the full chart is an explicit hypothesis of the last result. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

/-- This chart includes non-Hermitian solutions. Row a is fixed to one. -/
def shapeChart (a : Label) : Set (Matrix Label Label ℂ) :=
  {G | G.rank ≤ 4 ∧ (∀ i, G i i = 1) ∧
    (∀ i j, i ≠ j → G i j * G j i = 1/5) ∧ ∀ j, G a j = 1}

variable (S T : SIC) (a : Label)

/-- Diagonal similarity, not a phase change on the unit representatives. -/
def chartGram : Matrix Label Label ℂ := Matrix.of fun i j =>
  overlap (S.v a) (S.v i) * overlap (S.v i) (S.v j) / overlap (S.v a) (S.v j)

theorem overlap_reciprocal (i j : Label) :
    overlap (S.v i) (S.v j) * overlap (S.v j) (S.v i) =
      if i=j then 1 else 1/5 := by
  have t := S.tr_pair i j
  rw [P, P, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (S.v i)] at t
  exact t

theorem chartGram_mem : S.chartGram a ∈ shapeChart a := by
  let x : Matrix Label (Fin 4) ℂ :=
    .of fun i k => overlap (S.v a) (S.v i) * star (S.v i k)
  let y : Matrix (Fin 4) Label ℂ :=
    .of fun k j => S.v j k * (overlap (S.v a) (S.v j))⁻¹
  have hxy : S.chartGram a = x*y := by
    ext i j
    simp only [chartGram, of_apply, x, y, Matrix.mul_apply, overlap, dotProduct,
      Pi.star_apply, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxy]
    exact (Matrix.rank_mul_le_left x y).trans (by simpa using x.rank_le_card_width)
  · intro i
    simp [chartGram, S.unit, S.overlap_nonzero]
  · intro i j h
    have e := S.overlap_reciprocal i j
    rw [if_neg h] at e
    simp only [chartGram, of_apply]
    rw [← e]
    have hi := S.overlap_nonzero a i
    have hj := S.overlap_nonzero a j
    field_simp
  · intro j
    simp [chartGram, S.unit, S.overlap_nonzero]

theorem chart_triple (i j : Label) :
    S.triple a i j = S.chartGram a i j * (if a=j then 1 else 1/5) := by
  rw [← S.overlap_reciprocal a j]
  have hj := S.overlap_nonzero a j
  simp only [triple, chartGram, of_apply]
  field_simp

/-- This equivalence still distinguishes ordered labels. -/
theorem chart_eq_iff : S.chartGram a = T.chartGram a ↔ S.EquivalentVia T 1 := by
  rw [S.equivalentVia_iff_triple T 1 a]
  simp only [Equiv.Perm.one_apply]
  constructor
  · intro h i j
    rw [S.chart_triple a i j, T.chart_triple a i j, h]
  · intro h
    ext i j
    have e := h i j
    rw [S.chart_triple a i j, T.chart_triple a i j] at e
    exact mul_right_cancel₀ (by split <;> norm_num) e

/-- An explicit finite cover by labelled unitary orbits, conditional on the
complex chart. Allowing permutations only enlarges each orbit. -/
theorem finite_physical_of_chart (h : (shapeChart a).Finite) :
    ∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1 := by
  let f : SIC → Matrix Label Label ℂ := fun U => U.chartGram a
  have hf : (Set.range f).Finite := h.subset (by
    rintro _ ⟨U, rfl⟩
    exact U.chartGram_mem a)
  let g : Set.range f → SIC := fun x => x.property.choose
  letI : Finite (Set.range f) := hf
  refine ⟨Set.range g, Set.finite_range g, fun U => ?_⟩
  let x : Set.range f := ⟨f U,U,rfl⟩
  exact ⟨g x, ⟨x,rfl⟩, (U.chart_eq_iff (g x) a).mp x.property.choose_spec.symm⟩

end Sic4.SIC
