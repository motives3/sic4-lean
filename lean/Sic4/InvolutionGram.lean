import Sic4.InvolutionCross

/-! Quadratic identities for the unnormalized Gram matrices of the two
components of a free involution. -/

noncomputable section
namespace Sic4.SIC.InvolutionData
open Matrix
open scoped Matrix

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} (d : S.InvolutionData W σ)

private theorem component_factor (S : SIC) (W : Mat) (δ : ℂ) (i j k : Label) :
    S.component W δ i k * S.component W δ k j =
    overlap (S.v i) ((eigHalf W δ * S.P k * eigHalf W δ) *ᵥ S.v j) := by
  have act (x : Vec) : S.P k *ᵥ x = overlap (S.v k) x • S.v k := by
    rw [P, vecMulVec_mulVec]
    funext l
    exact mul_comm _ _
  rw [← mulVec_mulVec, ← mulVec_mulVec, act, mulVec_smul, overlap, dotProduct_smul,
    smul_eq_mul, mul_comm]
  rfl

include d

theorem component_diagonal (δ : ℂ) (hd : δ^2=1) (i : Label)
    (hi : i ∈ S.pairReps W σ rootFive 1) :
    S.component W δ i i = halfMass rootFive 1 δ := by
  have h := ((d.quartets 1 δ (one_pow _) hd).2.2.1 i hi).1
  rwa [P, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h

theorem component_star (δ : ℂ) (hd : δ^2=1) (i j : Label) :
    star (S.component W δ i j) = S.component W δ j i := by
  rw [component, component, overlap, overlap, ← Matrix.star_dotProduct,
    star_mulVec, (d.planes δ hd).1, ← dotProduct_mulVec]

theorem component_sum (δ : ℂ) (hd : δ^2=1) (i j : Label) :
    (∑ k ∈ S.pairReps W σ rootFive 1, S.component W δ i k * S.component W δ k j) =
      2 * halfMass rootFive 1 δ * S.component W δ i j := by
  let E := eigHalf W δ
  let p := halfMass rootFive 1 δ
  let F := S.pairReps W σ rootFive 1
  obtain ⟨_, hp, _, hs⟩ := d.quartets 1 δ (one_pow _) hd
  have h : (∑ k ∈ F, E * S.P k * E) = (2 * p) • E := by
    calc
      _ = p • ∑ k ∈ F, S.compressed E p k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [compressed, smul_smul, mul_inv_cancel₀ (show p ≠ 0 from hp), one_smul]
      _ = _ := by
        change p • (∑ k ∈ S.pairReps W σ rootFive 1,
          S.compressed (eigHalf W δ) (halfMass rootFive 1 δ) k) = _
        rw [hs, smul_smul, mul_comm]
  calc
    _ = overlap (S.v i) ((∑ k ∈ F, E * S.P k * E) *ᵥ S.v j) := by
      rw [overlap, Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => component_factor S W δ i j k
    _ = _ := by rw [h, smul_mulVec, overlap, dotProduct_smul, smul_eq_mul]; rfl

end Sic4.SIC.InvolutionData
