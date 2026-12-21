import Sic4.Equivalence

/-! Antiunitary actions in the standard coordinates of ℂ⁴. Complex
conjugation acts on Hermitian projectors by transpose. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

/-- The antiunitary sends v to U times its entrywise conjugate. -/
def AntiVia (S : SIC) (U : Mat) (σ : Equiv.Perm Label) : Prop :=
  Uᴴ * U = 1 ∧ ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧
    U *ᵥ star (S.v i) = z • S.v (σ i)

namespace AntiVia

variable {S : SIC} {U : Mat} {σ : Equiv.Perm Label} (d : S.AntiVia U σ)

include d

theorem projector (i : Label) : U * (S.P i)ᵀ * Uᴴ = S.P (σ i) := by
  obtain ⟨z, hz, he⟩ := d.2 i
  have hp : star (z • S.v (σ i)) = star z • star (S.v (σ i)) := by
    funext j
    simp
  have hn : z * star z = 1 := by rw [Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have h : S.v i ᵥ* Uᴴ = star (U *ᵥ star (S.v i)) := by rw [star_mulVec, star_star]
  rw [P, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, h, he, hp, smul_vecMulVec,
    vecMulVec_smul, smul_smul, hn, one_smul, P]

theorem square :
    (U * (Uᴴ)ᵀ)ᴴ * (U * (Uᴴ)ᵀ) = 1 ∧ S.PermutesRays (U * (Uᴴ)ᵀ) (σ * σ) := by
  constructor
  · have h : ((Uᴴ)ᵀ)ᴴ = Uᵀ := by
      ext i j
      simp [conjTranspose_apply]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, d.1,
      one_mul, h, ← transpose_mul, d.1, transpose_one]
  · intro i
    obtain ⟨z, hz, he⟩ := d.2 i
    obtain ⟨w, hw, hf⟩ := d.2 (σ i)
    have h : (Uᴴ)ᵀ *ᵥ S.v i = star (U *ᵥ star (S.v i)) := by
      rw [star_mulVec, star_star, ← vecMul_transpose, transpose_transpose]
    have hp : star (z • S.v (σ i)) = star z • star (S.v (σ i)) := by
      funext j
      simp
    refine ⟨star z * w, ?_, ?_⟩
    · rw [map_mul, Complex.star_def, Complex.normSq_conj, hz, hw, one_mul]
    · rw [← mulVec_mulVec, h, he, hp, mulVec_smul, hf, smul_smul, Equiv.Perm.mul_apply]

theorem triples (a i j : Label) :
    star (S.triple a i j) = S.triple (σ a) (σ i) (σ j) := by
  have h : star (S.triple a i j) = ((S.P a)ᵀ * (S.P i)ᵀ * (S.P j)ᵀ).trace := by
    rw [S.triple_trace, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      P_hermitian, P_hermitian, P_hermitian,
      ← trace_transpose ((S.P a)ᵀ * (S.P i)ᵀ * (S.P j)ᵀ),
      transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, transpose_transpose]
  rw [h, S.triple_trace, ← d.projector, ← d.projector, ← d.projector]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, d.1, one_mul]
  rw [trace_mul_comm U]
  simp only [Matrix.mul_assoc, d.1, mul_one]

end AntiVia

private theorem overlap_conjugate (x y : Vec) :
    overlap (star x) (star y) = star (overlap x y) := by
  rw [overlap, overlap, star_star, dotProduct_comm, ← Matrix.star_dotProduct]

/-- Entrywise conjugation in the chosen coordinates. -/
def conjugateFrame (S : SIC) : SIC where
  v i := star (S.v i)
  unit i := by rw [overlap_conjugate, S.unit, star_one]
  angle i j hij := by
    rw [overlap_conjugate, Complex.star_def, Complex.normSq_conj, S.angle i j hij]

theorem conjugateFrame_triple (S : SIC) (a i j : Label) :
    S.conjugateFrame.triple a i j = star (S.triple a i j) := by
  simp only [triple, conjugateFrame, overlap_conjugate, StarMul.star_mul]
  ring

/-- A single mark detects the existence of an antiunitary inducing σ. -/
theorem anti_iff_triple (S : SIC) (σ : Equiv.Perm Label) (a : Label) :
    (∃ U : Mat, S.AntiVia U σ) ↔
      ∀ i j, star (S.triple a i j) = S.triple (σ a) (σ i) (σ j) := by
  change S.conjugateFrame.EquivalentVia S σ ↔ _
  rw [S.conjugateFrame.equivalentVia_iff_triple S σ a]
  simp only [S.conjugateFrame_triple]

end Sic4.SIC
