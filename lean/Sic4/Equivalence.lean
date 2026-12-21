import Sic4.Triple
import Sic4.ExampleWeyl

/-! Transport of the projective symmetry group and Weyl covariance
under unitary equivalence with a specified relabeling. -/
noncomputable section
namespace Sic4.SIC.EquivalentVia
open Matrix Complex
open scoped Matrix

variable {S T R : SIC} {σ τ : Equiv.Perm Label}

theorem refl (S : SIC) : S.EquivalentVia S 1 :=
  ⟨1, by simp, fun i => ⟨1, by simp, by simp⟩⟩

theorem trans (h : S.EquivalentVia T σ) (k : T.EquivalentVia R τ) :
    S.EquivalentVia R (τ*σ) := by
  apply (S.equivalentVia_iff_triple R _ 0).mpr
  intro i j
  exact ((S.equivalentVia_iff_triple T σ 0).mp h i j).trans
    ((T.equivalentVia_iff_triple R τ (σ 0)).mp k (σ i) (σ j))

theorem symm (h : S.EquivalentVia T σ) : T.EquivalentVia S σ⁻¹ := by
  apply (T.equivalentVia_iff_triple S _ 0).mpr
  intro i j
  simpa only [Equiv.Perm.apply_inv_self] using
    ((S.equivalentVia_iff_triple T σ (σ⁻¹ 0)).mp h (σ⁻¹ i) (σ⁻¹ j)).symm

theorem conjugate (h : S.EquivalentVia T σ) {g : Equiv.Perm Label}
    (hg : g ∈ S.symmetryGroup) : σ * g * σ⁻¹ ∈ T.symmetryGroup := by
  have act : S.EquivalentVia S g := hg
  exact h.symm.trans (act.trans h)

def conjugation (h : S.EquivalentVia T σ) : S.symmetryGroup ≃ T.symmetryGroup where
  toFun g := ⟨_, h.conjugate g.property⟩
  invFun g := ⟨_, h.symm.conjugate g.property⟩
  left_inv g := by
    apply Subtype.ext
    change σ⁻¹ * (σ * g.val * σ⁻¹) * (σ⁻¹)⁻¹ = g.val
    simp [mul_assoc]
  right_inv g := by
    apply Subtype.ext
    change σ * (σ⁻¹ * g.val * (σ⁻¹)⁻¹) * σ⁻¹ = g.val
    simp [mul_assoc]

theorem card_eq (h : S.EquivalentVia T σ) :
    Nat.card S.symmetryGroup = Nat.card T.symmetryGroup := Nat.card_congr h.conjugation

theorem weyl (h : S.EquivalentVia T σ) (hs : S.WeylCovariant) : T.WeylCovariant := by
  obtain ⟨U, hu, action⟩ := h
  obtain ⟨X, Y, a, e, pair, rays⟩ := hs
  let C (M : Mat) := U * M * Uᴴ
  have one : C 1 = 1 := by rw [show C 1 = U * 1 * Uᴴ from rfl, mul_one, Matrix.mul_eq_one_comm.mp hu]
  have prod (M N : Mat) : C (M * N) = C M * C N := by
    unfold C
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U * M) Uᴴ U, hu, mul_one]
  have power (M : Mat) (n : ℕ) : C (M ^ n) = C M ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one]
    | succ n ih => rw [pow_succ, prod, ih, pow_succ]
  have unit (M : Mat) (hm : Mᴴ * M = 1) : (C M)ᴴ * C M = 1 := by
    have adj : (C M)ᴴ = C Mᴴ := by
      unfold C
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [adj, ← prod, hm, one]
  refine ⟨C X, C Y, σ a, e.trans σ,
    ⟨unit X pair.unit_X, unit Y pair.unit_Y, ?_, ?_, ?_⟩, ?_⟩
  · rw [← power, pair.fourth_X, one]
  · rw [← power, pair.fourth_Y, one]
  · rw [← prod, ← prod, pair.commute]
    unfold C
    rw [mul_smul_comm, smul_mul_assoc]
  intro p
  obtain ⟨c, hc, he⟩ := rays p
  obtain ⟨u, hnu, eu⟩ := action a
  obtain ⟨v, hnv, ev⟩ := action (e p)
  have nz : u ≠ 0 := by intro q; rw [q, map_zero] at hnu; exact zero_ne_one hnu
  have back : Uᴴ *ᵥ T.v (σ a) = u⁻¹ • S.v a := by
    calc
      _ = u⁻¹ • (u • (Uᴴ *ᵥ T.v (σ a))) := (inv_smul_smul₀ nz _).symm
      _ = _ := by rw [← mulVec_smul, ← eu, mulVec_mulVec, hu, one_mulVec]
  refine ⟨u⁻¹ * c * v, by rw [map_mul, map_mul, normSq_inv, hnu, hc, hnv, inv_one, one_mul, one_mul], ?_⟩
  rw [← power, ← power, ← prod]
  change (U * (X ^ p.1.val * Y ^ p.2.val) * Uᴴ) *ᵥ T.v (σ a) = _ • T.v (σ (e p))
  rw [← mulVec_mulVec, back, ← mulVec_mulVec, mulVec_smul, he, mulVec_smul, mulVec_smul,
    ev, smul_smul, smul_smul, mul_assoc]

theorem weyl_iff (h : S.EquivalentVia T σ) : S.WeylCovariant ↔ T.WeylCovariant :=
  ⟨h.weyl, h.symm.weyl⟩

end Sic4.SIC.EquivalentVia
