import Sic4.SixTest

/-! Transporting a prescribed partial antiunitary matching. -/

noncomputable section
namespace Sic4.Six

open Matrix Finset
open scoped Matrix

/-- A unitary matching of conjugated representatives on the prescribed
labels places a copy of the conjugate SIC through those lines. The map
on labels need only be specified correctly on the given set. -/
theorem transport (S : SIC) (B : Finset Label) (τ : Label → Label) (U : Mat)
    (hu : Uᴴ * U = 1)
    (h : ∀ i ∈ B, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ star (S.v (τ i)) = z • S.v i) :
    mirror S B := by
  have preserve (x y : Vec) : overlap (U *ᵥ x) (U *ᵥ y) = overlap x y := by
    rw [overlap, overlap, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]
  let T : SIC := {
    v := fun i => U *ᵥ S.conjugateFrame.v i
    unit := fun i => (preserve _ _).trans (S.conjugateFrame.unit i)
    angle := fun i j ij => by rw [preserve, S.conjugateFrame.angle i j ij] }
  refine ⟨T, 1, ⟨U, hu, fun i => ⟨1, by simp, ?_⟩⟩, ?_⟩
  · rw [one_smul]
    rfl
  · intro i hi
    obtain ⟨z, hz, eq⟩ := h i hi
    refine (S.mem_common T i).mpr ⟨τ i, ?_⟩
    have unit : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
    have scaled : star (z • S.v i) = star z • star (S.v i) := by
      funext a
      simp
    rw [SIC.P, SIC.P, show T.v (τ i) = z • S.v i from eq, scaled, smul_vecMulVec,
      vecMulVec_smul, smul_smul, unit, one_smul]

end Sic4.Six
