import Sic4.Rays
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! The permutation group of the rays, and the prime-order cases with few fixed labels. -/

noncomputable section
namespace Sic4

open Matrix
open scoped Matrix

theorem prime_dvd_moved (σ : Equiv.Perm Label) (hp : Nat.Prime (orderOf σ)) :
    orderOf σ ∣ 16 - (fixed σ).card := by
  have hc : fixed σ = σ.supportᶜ := by
    ext i
    simp [fixed, Equiv.Perm.mem_support]
  have hcard : Fintype.card Label = 16 := Fintype.card_fin _
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order hp
  suffices hh : orderOf σ ∣ Fintype.card Label - (fixed σ).card by
    rw [hcard] at hh
    exact hh
  rw [hc, ← Finset.card_compl, compl_compl, ← Equiv.Perm.sum_cycleType,
    hn, Multiset.sum_replicate, smul_eq_mul]
  exact dvd_mul_left _ _

namespace SIC

variable (S : SIC)

/-- All permutations induced by a unitary, allowing a separate phase for each label. -/
def symmetryGroup : Subgroup (Equiv.Perm Label) where
  carrier := {σ | ∃ U : Mat, Uᴴ * U = 1 ∧ S.PermutesRays U σ}
  one_mem' := by
    refine ⟨1, by simp, fun i => ⟨1, by simp, ?_⟩⟩
    simp
  mul_mem' := by
    rintro σ τ ⟨U, hu, hσ⟩ ⟨V, hv, hτ⟩
    refine ⟨U * V, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, one_mul, hv]
    · intro i
      obtain ⟨z, hz, he⟩ := hτ i
      obtain ⟨w, hw, hf⟩ := hσ (τ i)
      refine ⟨z * w, by rw [map_mul, hz, hw, one_mul], ?_⟩
      rw [← mulVec_mulVec, he, mulVec_smul, hf, smul_smul, Equiv.Perm.mul_apply]
  inv_mem' := by
    rintro σ ⟨U, hu, hσ⟩
    refine ⟨Uᴴ, ?_, ?_⟩
    · rw [conjTranspose_conjTranspose, Matrix.mul_eq_one_comm, hu]
    · intro i
      obtain ⟨z, hz, he⟩ := hσ (σ⁻¹ i)
      have hz0 : z ≠ 0 := by intro e; rw [e, map_zero] at hz; exact zero_ne_one hz
      have hh := congrArg (fun v => Uᴴ *ᵥ v) he
      simp only [mulVec_mulVec, hu, one_mulVec, Equiv.Perm.apply_inv_self, mulVec_smul] at hh
      refine ⟨z⁻¹, by rw [Complex.normSq_inv, hz, inv_one], ?_⟩
      rw [hh, smul_smul, inv_mul_cancel₀ hz0, one_smul]

theorem mem_symmetryGroup (σ : Equiv.Perm Label) :
    σ ∈ S.symmetryGroup ↔ ∃ U : Mat, Uᴴ * U = 1 ∧ S.PermutesRays U σ := Iff.rfl

theorem involution_fixed_card (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (ho : orderOf σ = 2) : (fixed σ).card = 0 := by
  obtain ⟨U, hu, act⟩ := (S.mem_symmetryGroup σ).mp hσ
  have ord (i : Label) : σ (σ i) = i := by
    have hh := pow_orderOf_eq_one σ
    rw [ho, sq] at hh
    rw [← Equiv.Perm.mul_apply, hh, Equiv.Perm.one_apply]
  have moves : ∃ b, σ b ≠ b := by
    by_contra hn
    have he : σ = 1 := by
      apply Equiv.ext
      intro i
      by_contra hi
      exact hn ⟨i, hi⟩
    rw [he, orderOf_one] at ho
    exact (by decide : (1 : ℕ) ≠ 2) ho
  have hf := S.ray_involution_free hu act ord moves
  simp [fixed, hf]

theorem small_prime_cases (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (hp : Nat.Prime (orderOf σ)) (hf : (fixed σ).card ≤ 2) :
    (orderOf σ = 2 ∧ (fixed σ).card = 0) ∨ (orderOf σ = 3 ∧ (fixed σ).card = 1) ∨
    (orderOf σ = 5 ∧ (fixed σ).card = 1) ∨ (orderOf σ = 7 ∧ (fixed σ).card = 2) := by
  have hd := prime_dvd_moved σ hp
  rcases (show (fixed σ).card = 0 ∨ (fixed σ).card = 1 ∨ (fixed σ).card = 2 by omega) with
    h0 | h1 | h2
  · rw [h0] at hd
    have he := hp.dvd_of_dvd_pow (show orderOf σ ∣ 2 ^ 4 from hd)
    exact Or.inl ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp he, h0⟩
  · rw [h1] at hd
    rcases hp.dvd_or_dvd (show orderOf σ ∣ 3 * 5 from hd) with he | he
    · exact Or.inr (Or.inl ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp he, h1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp he, h1⟩))
  · rw [h2] at hd
    rcases hp.dvd_or_dvd (show orderOf σ ∣ 2 * 7 from hd) with he | he
    · exact Or.inl ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp he,
        S.involution_fixed_card σ hσ ((Nat.prime_dvd_prime_iff_eq hp
          (by decide : Nat.Prime 2)).mp he)⟩
    · exact Or.inr (Or.inr (Or.inr
        ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp he, h2⟩))

/-- All fixed rays have a common eigenvalue for this lift. -/
theorem fixed_eigenvector {U : Mat} {σ : Equiv.Perm Label} (hu : Uᴴ * U = 1)
    (act : S.PermutesRays U σ) (a b : Label) (ha : σ a = a) (hb : σ b = b) :
    U *ᵥ S.v b = (U * S.P a).trace • S.v b := by
  have hc (i : Label) : U * S.P i = S.P (σ i) * U := by
    rw [← S.projector_action act i, Matrix.mul_assoc (U * S.P i), hu, mul_one]
  have hv : S.P b *ᵥ S.v b = S.v b := by
    have hh : star (S.v b) ⬝ᵥ S.v b = 1 := S.unit b
    rw [P, vecMulVec_mulVec, hh]
    simp
  calc
    _ = U *ᵥ (S.P b *ᵥ S.v b) := by rw [hv]
    _ = _ := by
      rw [mulVec_mulVec, S.scalar_on_fixed hc hb, S.same_fixed_value hc hb ha,
        smul_mulVec, hv]

theorem eigen_orthogonal_orbit {U : Mat} {σ : Equiv.Perm Label} (hu : Uᴴ * U = 1)
    (act : S.PermutesRays U σ) (x : Vec) {t : ℂ} (ht : U *ᵥ x = t • x)
    (j : Label) (h0 : overlap (S.v j) x = 0) (n : ℕ) :
    overlap (S.v ((σ ^ n) j)) x = 0 := by
  by_cases ht0 : t = 0
  · have hx := congrArg (fun y => Uᴴ *ᵥ y) ht
    simp only [mulVec_mulVec, hu, one_mulVec, ht0, zero_smul, mulVec_zero] at hx
    rw [hx, overlap, dotProduct_zero]
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨z, hz, he⟩ := act ((σ ^ n) j)
    have hz0 : star z ≠ 0 := by
      have hh : z ≠ 0 := by intro e; rw [e, map_zero] at hz; exact zero_ne_one hz
      exact star_ne_zero.mpr hh
    have hstar : star (z • S.v (σ ((σ ^ n) j))) =
        star z • star (S.v (σ ((σ ^ n) j))) := by funext l; simp
    have h : overlap (U *ᵥ S.v ((σ ^ n) j)) (U *ᵥ x) = 0 := by
      rw [overlap, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]
      exact ih
    rw [he, ht, overlap, hstar, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz0)).resolve_left ht0

theorem orthogonal_orbit_of_zero (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (a b j : Label) (ha : σ a = a) (hb : σ b = b) (z : ℂ)
    (h0 : overlap (S.v j) (S.v b - z • S.v a) = 0) (n : ℕ) :
    overlap (S.v ((σ ^ n) j)) (S.v b - z • S.v a) = 0 := by
  obtain ⟨U, hu, act⟩ := (S.mem_symmetryGroup σ).mp hσ
  refine S.eigen_orthogonal_orbit hu act _ (t := (U * S.P a).trace) ?_ j h0 n
  rw [mulVec_sub, mulVec_smul, S.fixed_eigenvector hu act a b ha hb,
    S.fixed_eigenvector hu act a a ha ha, smul_sub, smul_comm z]

theorem orthogonal_orbit (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (a b j : Label) (ha : σ a = a) (hb : σ b = b) (n : ℕ) :
    overlap (S.v ((σ ^ n) j))
      (S.v b - (overlap (S.v j) (S.v b) / overlap (S.v j) (S.v a)) • S.v a) = 0 := by
  apply S.orthogonal_orbit_of_zero σ hσ a b j ha hb
  have hne : overlap (S.v j) (S.v a) ≠ 0 := by
    by_cases hj : j = a
    · rw [hj, S.unit]
      exact one_ne_zero
    intro he
    have hv := S.angle j a hj
    rw [he, map_zero] at hv
    norm_num at hv
  simp only [overlap, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  unfold overlap at hne
  rw [div_mul_cancel₀ _ hne, sub_self]

end SIC
end Sic4
