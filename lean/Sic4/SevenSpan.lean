import Sic4.SevenMoment

/-! Extending vanishing of a mixed moment from four independent columns. -/
noncomputable section
namespace Sic4.Seven
open Finset Matrix
open scoped Matrix

/-- After conjugation the last linear factor gives an ordinary linear
functional of its parameter. Its values on four SIC columns suffice. -/
theorem fill (S T : SIC) (fs : S.FullSpark4) (f g : Test) (C : Finset Label)
    (hc : 4 ≤ C.card)
    (zero : ∀ i ∈ C, Q S T f (lin (S.v i) * g) = 0)
    (z : Vec) : Q S T f (lin z * g) = 0 := by
  let row (U V : SIC) : Vec :=
    ∑ i ∈ (U.common V)ᶜ, (f (U.v i) * star (g (U.v i))) • star (U.v i)
  let b := row S T - row T S
  have eval (u : Vec) : Q S T f (lin u * g) = b ⬝ᵥ u := by
    simp only [Q, Pi.mul_apply, StarMul.star_mul, lin_star, b, row, sub_dotProduct,
      sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_assoc]
  have card : Fintype.card (Fin 4) ≤ Fintype.card C := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let p (i : Fin 4) := (e i).val
  have inj : Function.Injective p := Subtype.val_injective.comp e.injective
  let A : Mat := Matrix.of fun k i => S.v (p i) k
  have unit : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp (fs p inj)
  have vanish : b = 0 := by
    apply Matrix.vecMul_injective_iff_isUnit.mpr unit
    change b ᵥ* A = (0 : Vec) ᵥ* A
    rw [Matrix.zero_vecMul]
    funext i
    change b ⬝ᵥ S.v (p i) = 0
    rw [← eval, zero (p i) (e i).property]
  rw [eval, vanish, zero_dotProduct]

end Sic4.Seven
