import Sic4.PauliGroup

/-! No anticommuting pair of involutions can act on the sixteen rays.
We first lift a commuting square root of one permutation. -/

namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {U V : Mat} {σ τ : Equiv.Perm Label}

private theorem unit_prod (X Y : Mat) (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) :
    (X * Y)ᴴ * (X * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, hx, one_mul, hy]

private theorem unit_nonzero {X : Mat} (h : Xᴴ * X = 1) : X ≠ 0 := by
  intro e
  rw [e, mul_zero] at h
  exact zero_ne_one h

private theorem fixed_scalar (hu : Uᴴ * U = 1) (h : S.PermutesRays U 1) :
    ∃ c : ℂ, U = c • (1 : Mat) := by
  refine S.scalar_of_fixes_all (σ := 1) (fun i => ?_) (fun _ => rfl)
  rw [← S.projector_action h i, Matrix.mul_assoc (U * S.P i), hu, mul_one]

/-- Two unitary lifts of the same label permutation are proportional. -/
theorem proportional_lifts (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (u : S.PermutesRays U σ) (v : S.PermutesRays V σ) : ∃ c : ℂ, U = c • V := by
  have act (i : Label) : Vᴴ * U * S.P i = S.P i * (Vᴴ * U) := by
    have e : U * S.P i = S.P (σ i) * U := by
      rw [← S.projector_action u i, Matrix.mul_assoc (U * S.P i), hu, mul_one]
    rw [Matrix.mul_assoc, e, ← S.projector_action v i]
    simp only [← Matrix.mul_assoc, hv, one_mul]
  obtain ⟨c, hc⟩ := S.scalar_of_fixes_all (σ := 1) act (fun _ => rfl)
  refine ⟨c, ?_⟩
  have q := congrArg (fun M => V * M) hc
  dsimp only at q
  rwa [← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hv, one_mul, mul_smul_comm, mul_one] at q

/-- All lifts of commuting projective involutions commute as matrices.
Neither lift needs a prescribed phase. -/
theorem involution_lifts_commute (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (u : S.PermutesRays U σ) (v : S.PermutesRays V τ)
    (hs : σ^2 = 1) (ht : τ^2 = 1) (hc : Commute σ τ) : U * V = V * U := by
  by_cases e : σ = 1
  · subst σ
    obtain ⟨c, eq⟩ := S.fixed_scalar hu u
    rw [eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have sm : σ ∈ S.symmetryGroup := ⟨U,hu,u⟩
  have tm : τ ∈ S.symmetryGroup := ⟨V,hv,v⟩
  obtain ⟨g, hg, gs, gc⟩ := S.commuting_square_root (S.standard_of_symmetry σ sm e)
    σ τ sm tm hs ht hc
  obtain ⟨C, hC, cr⟩ := (S.mem_symmetryGroup g).mp hg
  have cc := cr.comp cr
  rw [← sq g, gs] at cc
  obtain ⟨a, au⟩ := S.proportional_lifts hu (unit_prod C C hC hC) u cc
  have cv := cr.comp v
  rw [gc.eq] at cv
  obtain ⟨b, br⟩ := S.proportional_lifts (unit_prod C V hC hv) (unit_prod V C hv hC)
    cv (v.comp cr)
  have vv := v.comp v
  rw [← sq τ, ht] at vv
  obtain ⟨c, vs⟩ := S.fixed_scalar (unit_prod V V hv hv) vv
  have b2 : b*b = 1 := by
    have e : C * (V * V) = (b*b) • (C * (V * V)) := by
      calc
        _ = (b*b) • (V * V * C) := by
          rw [← Matrix.mul_assoc, br, smul_mul_assoc, Matrix.mul_assoc V C, br,
            mul_smul_comm, smul_smul, Matrix.mul_assoc V V]
        _ = _ := by rw [vs, smul_mul_assoc c, one_mul, mul_smul_comm, mul_one]
    exact (smul_left_injective ℂ (unit_nonzero (unit_prod C (V * V) hC (unit_prod V V hv hv))))
      (e.symm.trans (one_smul ℂ _).symm)
  rw [au, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, br, mul_smul_comm,
    ← Matrix.mul_assoc, br, smul_mul_assoc, smul_smul b, b2, one_smul, Matrix.mul_assoc]

/-- No commutation assumption is needed: projective involutions of
one SIC always have commuting unitary representatives, in every gauge. -/
theorem all_involution_lifts_commute (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (u : S.PermutesRays U σ) (v : S.PermutesRays V τ)
    (hs : σ^2 = 1) (ht : τ^2 = 1) : U * V = V * U :=
  S.involution_lifts_commute hu hv u v hs ht
    (S.permutation_involutions_commute σ τ ⟨U,hu,u⟩ ⟨V,hv,v⟩ hs ht)

private theorem period_of_square (u : S.PermutesRays U σ) (hs : U * U = 1) : σ^2 = 1 := by
  apply Equiv.Perm.ext
  intro i
  apply S.independent.injective
  rw [sq, ← S.projector_action (u.comp u) i, hs, conjTranspose_one, one_mul, mul_one]
  rfl

/-- Anticommuting unitary involutions cannot both permute the rays. -/
theorem no_anticommuting (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (u : S.PermutesRays U σ) (v : S.PermutesRays V τ)
    (usq : U * U = 1) (vsq : V * V = 1) (anti : U * V = -(V * U)) : False := by
  have h : Commute σ τ := by
    change σ*τ = τ*σ
    apply Equiv.Perm.ext
    intro i
    apply S.independent.injective
    rw [← S.projector_action (u.comp v) i, ← S.projector_action (v.comp u) i, anti,
      conjTranspose_neg, neg_mul, neg_mul_neg]
  have e := S.involution_lifts_commute hu hv u v (S.period_of_square u usq)
    (S.period_of_square v vsq) h
  rw [e] at anti
  have z : (2 : ℂ) • (V * U) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← anti, sub_self]
  exact (smul_eq_zero.mp z).elim (by norm_num) (unit_nonzero (unit_prod V U hv hu))

end Sic4.SIC
