import Sic4.Involution

/-! Interface in terms of vectors and phases, without assumed projector identities. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {U : Mat} {σ : Equiv.Perm Label}

def PermutesRays (U : Mat) (σ : Equiv.Perm Label) : Prop :=
  ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ S.v i = z • S.v (σ i)

theorem projector_action (h : S.PermutesRays U σ) (i : Label) :
    U * S.P i * Uᴴ = S.P (σ i) := by
  obtain ⟨z, hz, he⟩ := h i
  have hp : star (z • S.v (σ i)) = star z • star (S.v (σ i)) := by
    funext j
    simp
  have hz' : z * star z = 1 := by rw [Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  rw [P, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, he, hp, smul_vecMulVec,
    vecMulVec_smul, smul_smul, hz', one_smul, P]

/-- The order-two condition can be imposed on the permutation alone. -/
theorem ray_involution_free (hu : Uᴴ * U = 1) (h : S.PermutesRays U σ)
    (order : ∀ i, σ (σ i) = i) (moves : ∃ b, σ b ≠ b) : ∀ i, σ i ≠ i := by
  have comm (i : Label) : U * S.P i = S.P (σ i) * U := by
    rw [← S.projector_action h i, Matrix.mul_assoc (U * S.P i), hu, mul_one]
  have comm2 (i : Label) : (U * U) * S.P i = S.P i * (U * U) := by
    rw [Matrix.mul_assoc, comm i, ← Matrix.mul_assoc, comm (σ i), order, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := S.scalar_of_fixes_all (σ := 1) comm2 (fun _ => rfl)
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    have e : Uᴴ * (U * U) = 0 := by rw [hc, mul_zero]
    rw [← Matrix.mul_assoc, hu, one_mul] at e
    rw [e, mul_zero] at hu
    exact zero_ne_one hu
  exact S.projective_involution_free comm hc0 hc moves

/-- No phase normalization of the lift is needed to conclude trace zero. -/
theorem ray_involution_traceless (hu : Uᴴ * U = 1) (h : S.PermutesRays U σ)
    (order : ∀ i, σ (σ i) = i) (moves : ∃ b, σ b ≠ b) : U.trace = 0 := by
  have free := S.ray_involution_free hu h order moves
  have he : fixed σ = ∅ := by
    ext i
    simp [fixed, free i]
  have rev (i : Label) : Uᴴ * S.P i * U = S.P (σ i) := by
    have act := S.projector_action h (σ i)
    rw [order] at act
    rw [← act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, one_mul,
      Matrix.mul_assoc, hu, mul_one]
  have ht := S.fixed_trace Uᴴ U σ hu rev
  rw [he, Finset.card_empty, Nat.cast_zero, trace_conjTranspose,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at ht
  exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp ht.symm)

end Sic4.SIC
