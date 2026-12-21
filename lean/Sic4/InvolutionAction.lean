import Sic4.InvolutionQuartet
import Sic4.Rays
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! From a unitary acting on rays to a normalized Hermitian lift and its
two spectral planes. The phase is recovered from one moving diagonal entry. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {U W : Mat} {σ : Equiv.Perm Label}

def rootFive : ℂ := Real.sqrt 5

theorem sq_rootFive : rootFive ^ 2 = 5 := by
  unfold rootFive
  exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)

private theorem norm_scalar_square (hu : Uᴴ * U = 1)
    {t : ℂ} (ht : U * U = (t^2) • (1 : Mat)) : Complex.normSq t = 1 := by
  have hh : (U*U)ᴴ * (U*U) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu, one_mul, hu]
  rw [ht, conjTranspose_smul, conjTranspose_one, smul_mul_assoc, one_mul,
    smul_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, map_pow] at hh
  have h := congrArg (fun A : Mat => A 0 0) hh
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  have he : Complex.normSq t ^ 2 = 1 := by exact_mod_cast h
  exact (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one
    (by decide : 2 ≠ 0)).mp (he.trans (one_pow 2).symm)

theorem lift_involution (hu : Uᴴ * U = 1) (ha : S.PermutesRays U σ)
    (order : ∀ i, σ (σ i) = i) (moves : ∃ b, σ b ≠ b) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧
      (u • U)ᴴ * (u • U) = 1 ∧ (u • U) * (u • U) = 1 ∧ S.PermutesRays (u • U) σ := by
  have comm (i : Label) : U * S.P i = S.P (σ i) * U := by
    rw [← S.projector_action ha i, Matrix.mul_assoc (U * S.P i), hu, mul_one]
  have comm2 (i : Label) : (U * U) * S.P i = S.P i * (U * U) := by
    rw [Matrix.mul_assoc, comm i, ← Matrix.mul_assoc, comm (σ i), order, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := S.scalar_of_fixes_all (σ := 1) comm2 (fun _ => rfl)
  obtain ⟨j, hj⟩ := moves
  let t := rootFive * (U * S.P j).trace
  have ht : t^2 = c := by
    unfold t
    rw [mul_pow, sq_rootFive, S.entry_square comm hc, if_neg hj]
    ring
  have nt := norm_scalar_square hu (show U*U = (t^2) • (1:Mat) by rw [ht, hc])
  have nz : t ≠ 0 := by intro e; rw [e, map_zero] at nt; exact zero_ne_one nt
  have ni : Complex.normSq (t⁻¹) = 1 := by rw [Complex.normSq_inv, nt, inv_one]
  refine ⟨t⁻¹, ni, ?_, ?_, ?_⟩
  · rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ni, Complex.ofReal_one, one_smul, hu]
  · rw [smul_mul_assoc, mul_smul_comm, hc, ← ht, smul_smul, ← sq,
      smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ nz), one_smul]
  · intro i
    obtain ⟨r, hr, h⟩ := ha i
    refine ⟨t⁻¹ * r, by rw [map_mul, ni, hr, one_mul], ?_⟩
    rw [smul_mulVec, h, smul_smul]

/-- Inner product in one unnormalized component. -/
def component (W : Mat) (δ : ℂ) (i j : Label) : ℂ :=
  overlap (S.v i) (eigHalf W δ *ᵥ S.v j)

private theorem component_linear (W : Mat) (δ : ℂ) (i j : Label) :
    S.component W δ i j =
      (overlap (S.v i) (S.v j) + δ * overlap (S.v i) (W *ᵥ S.v j)) / 2 := by
  unfold component eigHalf overlap
  rw [smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Equations (1) and (2) of the involution argument in weighted coordinates.
The two spectral weights are already included in the components. -/
theorem orbit_components (ha : S.PermutesRays W σ)
    {i j : Label} (hi : i ≠ j) (hj : i ≠ σ j) :
    let a := S.component W 1 i j
    let b := S.component W (-1) i j
    Complex.normSq a + Complex.normSq b = 1 / 5 ∧ (a * star b).re = 0 := by
  intro a b
  have add : a + b = overlap (S.v i) (S.v j) := by
    dsimp only [a, b]
    rw [component_linear, component_linear]
    ring
  have sub : a - b = overlap (S.v i) (W *ᵥ S.v j) := by
    dsimp only [a, b]
    rw [component_linear, component_linear]
    ring
  obtain ⟨r, hr, h⟩ := ha j
  have plus : Complex.normSq (a + b) = 1/5 := by rw [add, S.angle i j hi]
  have minus : Complex.normSq (a - b) = 1/5 := by
    rw [sub, h, overlap, dotProduct_smul, smul_eq_mul, map_mul, hr, one_mul]
    exact S.angle _ _ hj
  rw [Complex.normSq_add] at plus
  rw [Complex.normSq_sub] at minus
  rw [Complex.star_def]
  constructor <;> linarith


private theorem scalar_sign_real (δ : ℂ) (hd : δ^2 = 1) : star δ = δ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans (one_pow 2).symm) with rfl | rfl <;> simp

private theorem spectral_selfadjoint (herm : Wᴴ = W) (δ : ℂ) (hd : δ^2 = 1) :
    (eigHalf W δ)ᴴ = eigHalf W δ := by
  rw [eigHalf, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    scalar_sign_real δ hd, herm]
  norm_num

private theorem compression_selfadjoint (herm : Wᴴ = W)
    (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) (i : Label) :
    let E := eigHalf W δ
    let p := halfMass rootFive ε δ
    (S.compressed E p i)ᴴ = S.compressed E p i := by
  intro E p
  have real : star (p⁻¹) = p⁻¹ := by
    unfold p halfMass
    have r : star rootFive = rootFive := by simp [rootFive, Complex.star_def]
    simp only [star_inv₀, star_div₀, star_add, star_one, StarMul.star_mul,
      scalar_sign_real ε he, scalar_sign_real δ hd, r, star_ofNat]
    ring
  have hh : Eᴴ = E := spectral_selfadjoint herm δ hd
  rw [compressed, conjTranspose_smul, real, conjTranspose_mul, conjTranspose_mul,
    hh, P_hermitian, Matrix.mul_assoc]

/-- Geometric data obtained from any nonidentity involution of the ray labels.
The sign ε selects a class of labels. The sign δ selects a spectral plane. -/
structure InvolutionData (S : SIC) (W : Mat) (σ : Equiv.Perm Label) : Prop where
  unitary : Wᴴ * W = 1
  square : W * W = 1
  hermitian : Wᴴ = W
  action : S.PermutesRays W σ
  period : ∀ i, σ (σ i) = i
  free : ∀ i, σ i ≠ i
  traceless : W.trace = 0
  signs : ∀ i, S.signHalf W rootFive i = 1 ∨ S.signHalf W rootFive i = -1
  sameSign : ∀ i, S.signHalf W rootFive (σ i) = S.signHalf W rootFive i
  halves : ∀ ε : ℂ, ε^2 = 1 → (S.halfLabels W rootFive ε).card = 8 ∧
    (∑ i ∈ S.halfLabels W rootFive ε, S.P i) = (2:ℂ) • (1:Mat) + (2*ε*rootFive/5) • W
  planes : ∀ δ : ℂ, δ^2 = 1 →
    let E := eigHalf W δ
    Eᴴ = E ∧ E.trace = 2 ∧ W * E = δ • E ∧ E * E = E
  quartets : ∀ ε δ : ℂ, ε^2 = 1 → δ^2 = 1 →
    let E := eigHalf W δ
    let p := halfMass rootFive ε δ
    let reps := S.pairReps W σ rootFive ε
    let Q := S.compressed E p
    reps.card = 4 ∧ p ≠ 0 ∧
      (∀ i ∈ reps, (E * S.P i).trace = p ∧ (Q i).trace = 1 ∧
        (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧ (∑ i ∈ reps, Q i) = (2 : ℂ) • E
  cross : ∀ i j, i ≠ j → i ≠ σ j →
    let a := S.component W 1 i j
    let b := S.component W (-1) i j
    Complex.normSq a + Complex.normSq b = 1 / 5 ∧ (a * star b).re = 0

/-- All conclusions begin with the unitary action on the sixteen rays. -/
theorem involution_structure (hu : Uᴴ * U = 1) (ha : S.PermutesRays U σ)
    (order : ∀ i, σ (σ i) = i) (moves : ∃ b, σ b ≠ b) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ S.InvolutionData (u • U) σ := by
  obtain ⟨u, h, unit, hw, act⟩ := S.lift_involution hu ha order moves
  let W := u • U
  have herm : Wᴴ = W := by
    calc
      Wᴴ = Wᴴ * (W * W) := by change _ = _ * ((u • U) * (u • U)); rw [hw, mul_one]
      _ = W := by rw [← Matrix.mul_assoc]; exact (congrArg (· * W) unit).trans (one_mul W)
  have free := S.ray_involution_free hu ha order moves
  have comm (i : Label) : W * S.P i = S.P (σ i) * W := by
    change (u • U) * S.P i = S.P (σ i) * (u • U)
    rw [← S.projector_action act i, Matrix.mul_assoc _ (u • U)ᴴ, unit, mul_one]
  obtain ⟨signs, same, halves⟩ := S.involution_halves comm hw free rootFive sq_rootFive
  refine ⟨u, h, unit, hw, herm, act, order, free, S.involution_trace_zero comm hw free,
    signs, same, halves, ?_, ?_, fun _ _ hi hj => S.orbit_components act hi hj⟩
  · intro δ hd
    exact ⟨spectral_selfadjoint herm δ hd, S.involution_eigHalf comm hw free δ hd⟩
  · intro ε δ he hd
    obtain ⟨card, hp, each, sum⟩ :=
      S.involution_quartet comm hw free rootFive ε δ sq_rootFive he hd
    refine ⟨card, hp, ?_, sum⟩
    intro i hi
    obtain ⟨mass, tr, idem⟩ := each i hi
    exact ⟨mass, tr, S.compression_selfadjoint herm ε δ he hd i, idem⟩

end Sic4.SIC
