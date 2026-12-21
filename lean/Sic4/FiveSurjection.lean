import Sic4.FiveInput

/-! A surjectivity test for five fixed measurements and a boundary point. -/
noncomputable section
namespace Sic4.Five
open Matrix Sic4.Six Finset
open scoped Matrix

def certificate (S : SIC) (t : I → Label) (z w : Vec) : Prop :=
  ∃ N : Fin 8 → Pencil,
    (∀ j, ∀ i ∈ (base t)ᶜ, value (N j) (S.v i) = 0) ∧
    (∀ j, w ⬝ᵥ (atVec (N j) z *ᵥ z) = 0) ∧
    ∀ (c : Fin 8 → ℂ) (L : Vec →ₗ[ℂ] ℂ), L z = 0 →
      (∀ i ∈ (base t)ᶜ, (∑ j, c j * jet (Six.measure S t) (N j) (S.v i)) = L (S.v i)) →
      c = 0

def onto (S : SIC) (t : I → Label) (z w : Vec) : Prop :=
  ∀ (y : Label → ℂ) (b : ℂ), ∃ (M : Pencil) (l : Vec →ₗ[ℂ] ℂ),
    (∀ i ∈ (base t)ᶜ, value M (S.v i) = 0) ∧
    w ⬝ᵥ (atVec M z *ᵥ z) = 0 ∧
    (∀ i ∈ (base t)ᶜ, jet (Six.measure S t) M (S.v i) - l (S.v i) = y i) ∧
    l z = b

end Sic4.Five
