import Sic4.AntiAction

/-! Recovering a Gram matrix on a subset from conjugate marked triples. -/
noncomputable section
namespace Sic4.Six
open Matrix

/-- Only the marked triples on the specified labels are required.
The diagonal instances also recover the norms of the phase factors. -/
theorem rephase (S : SIC) (B : Finset Label) (τ : Label → Label) (a : Label)
    (h : ∀ i ∈ B, ∀ j ∈ B, S.triple a i j = star (S.triple (τ a) (τ i) (τ j))) :
    ∃ z : Label → ℂ, (∀ i ∈ B, Complex.normSq (z i) = 1) ∧
      ∀ i ∈ B, ∀ j ∈ B, overlap (z i • star (S.v (τ i))) (z j • star (S.v (τ j))) =
        overlap (S.v i) (S.v j) := by
  let T := S.conjugateFrame
  let z (i : Label) := overlap (T.v (τ i)) (T.v (τ a)) / overlap (S.v i) (S.v a)
  have rev (x y : Vec) : star (overlap x y) = overlap y x := by
    rw [overlap, overlap, ← Matrix.star_dotProduct]
  have scale (x y : Vec) (u v : ℂ) :
      overlap (u • x) (v • y) = star u * v * overlap x y := by
    have e : star (u • x) = star u • star x := by funext i; simp
    rw [overlap, overlap, e, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have right (j : Label) :
      z j * overlap (S.v j) (S.v a) = overlap (T.v (τ j)) (T.v (τ a)) :=
    div_mul_cancel₀ _ (S.overlap_nonzero j a)
  have left (i : Label) :
      overlap (S.v a) (S.v i) * star (z i) = overlap (T.v (τ a)) (T.v (τ i)) := by
    simpa only [StarMul.star_mul, rev] using congrArg star (right i)
  have gram (i) (hi : i ∈ B) (j) (hj : j ∈ B) :
      overlap (z i • T.v (τ i)) (z j • T.v (τ j)) = overlap (S.v i) (S.v j) := by
    rw [scale]
    apply mul_left_cancel₀ (S.overlap_nonzero a i)
    apply mul_right_cancel₀ (S.overlap_nonzero j a)
    have e : S.triple a i j = T.triple (τ a) (τ i) (τ j) :=
      (h i hi j hj).trans (S.conjugateFrame_triple _ _ _).symm
    unfold SIC.triple at e
    rw [← left i, ← right j] at e
    linear_combination -e
  refine ⟨z, ?_, gram⟩
  intro i hi
  have e := gram i hi i hi
  rw [scale, T.unit, S.unit, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at e
  exact_mod_cast e

end Sic4.Six
