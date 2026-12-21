import Sic4.Trade
import Sic4.Character

/-! Quadratic moments on the parts of two SICs outside their common rays. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

private theorem common_totals (S T : SIC) (F : Mat → ℂ) :
    (∑ i ∈ S.common T, F (S.P i)) = ∑ j ∈ T.common S, F (T.P j) := by
  choose g hg using fun i hi => (S.mem_common T i).mp hi
  refine Finset.sum_bij g ?_ ?_ ?_ ?_
  · intro i hi
    exact (T.mem_common S _).mpr ⟨i, (hg i hi).symm⟩
  · intro i hi j hj eq
    exact S.independent.injective ((hg i hi).trans ((congrArg T.P eq).trans (hg j hj).symm))
  · intro j hj
    obtain ⟨i, e⟩ := (T.mem_common S j).mp hj
    have hi := (S.mem_common T i).mpr ⟨j, e.symm⟩
    exact ⟨i, hi, T.independent.injective ((hg i hi).symm.trans e.symm)⟩
  · intro i hi
    exact congrArg F (hg i hi)

/-- Subtracting equal projectors from two designs preserves equality of
the mixed moments, even for different phases and different labels. -/
theorem residual_two_design (S T : SIC) (a b u v : Vec) :
    (∑ i ∈ (S.common T)ᶜ, (a ⬝ᵥ S.v i) * (b ⬝ᵥ S.v i) *
      (star (S.v i) ⬝ᵥ u) * (star (S.v i) ⬝ᵥ v)) =
    ∑ i ∈ (T.common S)ᶜ, (a ⬝ᵥ T.v i) * (b ⬝ᵥ T.v i) *
      (star (T.v i) ⬝ᵥ u) * (star (T.v i) ⬝ᵥ v) := by
  let A : Mat := vecMulVec u a
  let B : Mat := vecMulVec v b
  let F (Q : Mat) := (A * Q).trace * (B * Q).trace
  have term (X : SIC) (i) : F (X.P i) =
      (a ⬝ᵥ X.v i) * (b ⬝ᵥ X.v i) * (star (X.v i) ⬝ᵥ u) * (star (X.v i) ⬝ᵥ v) := by
    simp only [F, A, B, P, vecMulVec_mul_vecMulVec, trace_vecMulVec,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm u, dotProduct_comm v]
    ring
  have all : (∑ i, F (S.P i)) = ∑ j, F (T.P j) := by
    apply mul_left_cancel₀ (show (5 : ℂ) ≠ 0 by norm_num)
    exact (S.second_moment A B).trans (T.second_moment A B).symm
  rw [← Finset.sum_add_sum_compl (S.common T), ← Finset.sum_add_sum_compl (T.common S),
    common_totals S T F] at all
  simpa only [term] using add_left_cancel all

/-- Dual functionals for a pair of different SIC vectors. -/
theorem dual_pair (S : SIC) (i j : Label) (ij : i ≠ j) :
    ∃ a b : Vec, a ⬝ᵥ S.v i = 1 ∧ a ⬝ᵥ S.v j = 0 ∧ b ⬝ᵥ S.v i = 0 ∧ b ⬝ᵥ S.v j = 1 := by
  have left (r s : Label) (rs : r ≠ s) :
      ∃ a : Vec, a ⬝ᵥ S.v r = 1 ∧ a ⬝ᵥ S.v s = 0 := by
    have pair : overlap (S.v r) (S.v s) * overlap (S.v s) (S.v r) = 1/5 := by
      have e := S.tr_pair r s
      rw [if_neg rs, P, P, vecMulVec_mul_vecMulVec, trace_vecMulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_comm (S.v r)] at e
      exact e
    refine ⟨(5/4 : ℂ) • (star (S.v r) - overlap (S.v r) (S.v s) • star (S.v s)), ?_, ?_⟩
    · rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← overlap, ← overlap, S.unit, pair]
      norm_num
    · rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← overlap, ← overlap, S.unit]
      ring
  obtain ⟨a, ai, aj⟩ := left i j ij
  obtain ⟨b, bj, bi⟩ := left j i ij.symm
  exact ⟨a, b, ai, aj, bi, bj⟩

end Sic4.SIC
