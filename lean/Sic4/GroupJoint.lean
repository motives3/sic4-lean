import Sic4.GroupPair
import Sic4.InvolutionAction
import Mathlib.LinearAlgebra.Trace

/-! Simultaneous eigenspaces of two commuting lifts.
The projectors are defined without choosing eigenvectors. -/

noncomputable section
namespace Sic4.SIC
open Matrix MulAction
open scoped Matrix

structure JointData (S : SIC) (U V : Mat) (σ τ : Equiv.Perm Label) : Prop where
  first : S.InvolutionData U σ
  second : S.InvolutionData V τ
  commuting : U * V = V * U
  commuteLabels : Commute σ τ
  distinct : σ ≠ τ
  free : ∀ i, (σ * τ) i ≠ i
  tr : (U * V).trace = 0
  signs : ∀ i, S.signHalf (U * V) rootFive i = 1 ∨ S.signHalf (U * V) rootFive i = -1

variable (S : SIC) {U V : Mat} {σ τ : Equiv.Perm Label}

private theorem perm_period {σ : Equiv.Perm Label} (ho : orderOf σ = 2) :
    (∀ i, σ (σ i) = i) ∧ ∃ b, σ b ≠ b := by
  constructor
  · intro i
    exact congrArg (fun t : Equiv.Perm Label => t i)
      (show σ*σ = 1 by rw [← sq, ← ho, pow_orderOf_eq_one])
  · by_contra! h
    have e : σ = 1 := Equiv.Perm.ext h
    rw [e, orderOf_one] at ho
    contradiction

theorem joint_data (hσ : orderOf σ = 2) (hτ : orderOf τ = 2) (hne : σ ≠ τ)
    (comm : Commute σ τ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (ru : S.PermutesRays U σ) (rv : S.PermutesRays V τ) (hc : U * V = V * U) :
    ∃ u v : ℂ, Complex.normSq u = 1 ∧ Complex.normSq v = 1 ∧
      S.JointData (u • U) (v • V) σ τ := by
  obtain ⟨u, nu, du⟩ :=
    S.involution_structure hu ru (perm_period hσ).1 (perm_period hσ).2
  obtain ⟨v, nv, dv⟩ :=
    S.involution_structure hv rv (perm_period hτ).1 (perm_period hτ).2
  let X := u • U
  let Y := v • V
  have xy : X * Y = Y * X := by
    unfold X Y
    rw [smul_mul_assoc, mul_smul_comm, hc, smul_mul_assoc, mul_smul_comm, smul_comm]
  have pi : orderOf (σ*τ) = 2 := by
    apply orderOf_eq_prime
    · rw [comm.mul_pow, ← hσ, pow_orderOf_eq_one]
      rw [hσ, ← hτ, pow_orderOf_eq_one, one_mul]
    · intro e
      exact hne ((mul_eq_one_iff_eq_inv.mp e).trans (inv_eq_self_of_orderOf_eq_two hτ))
  have p := perm_period pi
  have unit : (X*Y)ᴴ * (X*Y) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, du.unitary,
      one_mul, dv.unitary]
  have prod : S.PermutesRays (X*Y) (σ*τ) := by
    intro i
    obtain ⟨c, nc, eq⟩ := dv.action i
    obtain ⟨d, nd, ex⟩ := du.action (τ i)
    refine ⟨c*d, by rw [map_mul, nc, nd, one_mul], ?_⟩
    rw [← mulVec_mulVec, eq, mulVec_smul, ex, smul_smul, Equiv.Perm.mul_apply]
  have free := S.ray_involution_free unit prod p.1 p.2
  have act (i : Label) : (X*Y) * S.P i = S.P ((σ*τ) i) * (X*Y) := by
    rw [← S.projector_action prod i, Matrix.mul_assoc (X*Y * S.P i), unit, mul_one]
  have inv : X*Y * (X*Y) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y X, ← xy, Matrix.mul_assoc X Y Y,
      dv.square, mul_one, du.square]
  exact ⟨u, v, nu, nv, du, dv, xy, comm, hne, free,
    S.involution_trace_zero act inv free,
    (S.involution_halves act inv free rootFive sq_rootFive).1⟩

theorem hermitian_pair {G : Subgroup (Equiv.Perm Label)}
    (hG : G ≤ S.symmetryGroup) (ht : IsPretransitive G Label) :
    ∃ σ ∈ G, ∃ τ ∈ G, ∃ U V : Mat, S.JointData U V σ τ := by
  obtain ⟨σ, hs, τ, ht', hσ, hτ, hn, comm, U, V, hu, hv, ru, rv, hc⟩ :=
    S.commuting_involutions hG ht
  obtain ⟨u, v, _, _, h⟩ := S.joint_data hσ hτ hn comm hu hv ru rv hc
  exact ⟨σ, hs, τ, ht', _, _, h⟩

def joint (U V : Mat) (ε δ : ℂ) : Mat := eigHalf U ε * eigHalf V δ

private theorem rank_of_projection (E : Mat) (h : E * E = E) (ht : E.trace = 1) :
    Module.finrank ℂ (LinearMap.range E.toLin') = 1 := by
  let L : Vec →ₗ[ℂ] Vec := E.toLin'
  let R := LinearMap.range L
  have sqL : L.comp L = L := by
    change E.toLin'.comp E.toLin' = _
    rw [← Matrix.toLin'_mul, h]
  have rev : L.rangeRestrict.comp R.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun sqL y)
  rw [← Matrix.trace_toLin'_eq] at ht
  change LinearMap.trace ℂ Vec (R.subtype.comp L.rangeRestrict) = 1 at ht
  rw [LinearMap.trace_comp_comm', rev, LinearMap.trace_id] at ht
  exact_mod_cast ht

namespace JointData

variable {S : SIC} (d : S.JointData U V σ τ)
include d

theorem joint_eigen (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) :
    U * joint U V ε δ = ε • joint U V ε δ ∧ V * joint U V ε δ = δ • joint U V ε δ := by
  have hc : V * eigHalf U ε = eigHalf U ε * V := by
    rw [eigHalf, mul_smul_comm, mul_add, mul_one, mul_smul_comm, ← d.commuting,
      smul_mul_assoc, add_mul, one_mul, smul_mul_assoc]
  constructor
  · rw [joint, ← Matrix.mul_assoc, (d.first.planes ε he).2.2.1, smul_mul_assoc]
  · rw [joint, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, (d.second.planes δ hd).2.2.1,
      mul_smul_comm]

theorem joint_rank_one (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) :
    let E := joint U V ε δ
    Eᴴ = E ∧ E * E = E ∧ E.trace = 1 ∧ Module.finrank ℂ (LinearMap.range E.toLin') = 1 := by
  have hc : eigHalf V δ * eigHalf U ε = eigHalf U ε * eigHalf V δ := by
    have hv : V * eigHalf U ε = eigHalf U ε * V := by
      rw [eigHalf, mul_smul_comm, mul_add, mul_one, mul_smul_comm, ← d.commuting,
        smul_mul_assoc, add_mul, one_mul, smul_mul_assoc]
    rw [show eigHalf V δ = (1/2 : ℂ) • ((1 : Mat) + δ • V) from rfl, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, hv,
      mul_smul_comm, mul_add, mul_one, mul_smul_comm]
  have idm : joint U V ε δ * joint U V ε δ = joint U V ε δ := by
    rw [joint, Matrix.mul_assoc, ← Matrix.mul_assoc (eigHalf V δ) (eigHalf U ε), hc,
      Matrix.mul_assoc (eigHalf U ε) (eigHalf V δ), (d.second.planes δ hd).2.2.2,
      ← Matrix.mul_assoc, (d.first.planes ε he).2.2.2]
  have tr : (joint U V ε δ).trace = 1 := by
    norm_num [joint, eigHalf, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      trace_one, d.first.traceless, d.second.traceless, d.tr]
  refine ⟨?_, idm, tr, rank_of_projection _ idm tr⟩
  rw [joint, conjTranspose_mul, (d.first.planes ε he).1, (d.second.planes δ hd).1, hc]


theorem joint_orthogonal (ε δ ε' δ' : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1)
    (he' : ε'^2 = 1) (hd' : δ'^2 = 1) (hne : ε ≠ ε' ∨ δ ≠ δ') :
    joint U V ε δ * joint U V ε' δ' = 0 := by
  let E := joint U V ε δ
  let E' := joint U V ε' δ'
  have kill (X : Mat) (a b : ℂ) (h : Xᴴ = X) (ha : a^2 = 1) (hne : a ≠ b)
      (hx : X * E = a • E) (hy : X * E' = b • E') : E * E' = 0 := by
    have sa : star a = a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans (one_pow 2).symm) with rfl | rfl <;> simp
    have eh : Eᴴ = E := (d.joint_rank_one ε δ he hd).1
    have rev := congrArg Matrix.conjTranspose hx
    rw [conjTranspose_mul, h, eh, conjTranspose_smul, sa, eh] at rev
    have eq : a • (E * E') = b • (E * E') := by
      rw [← smul_mul_assoc, ← rev, Matrix.mul_assoc, hy, mul_smul_comm]
    exact (smul_eq_zero.mp (show (a-b) • (E*E') = 0 by rw [sub_smul, eq, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)
  rcases hne with hn | hn
  · exact kill U ε ε' d.first.hermitian he hn
      (d.joint_eigen ε δ he hd).1 (d.joint_eigen ε' δ' he' hd').1
  · exact kill V δ δ' d.second.hermitian hd hn
      (d.joint_eigen ε δ he hd).2 (d.joint_eigen ε' δ' he' hd').2

omit d in
theorem joint_sum (U V : Mat) :
    joint U V 1 1 + joint U V 1 (-1) + (joint U V (-1) 1 + joint U V (-1) (-1)) = 1 := by
  have full (X : Mat) : eigHalf X 1 + eigHalf X (-1) = 1 := by
    rw [eigHalf, eigHalf, one_smul, neg_one_smul, ← smul_add, add_add_add_comm,
      add_neg_cancel, add_zero, ← two_smul ℂ, smul_smul]
    norm_num
  rw [joint, joint, joint, joint, ← mul_add, ← mul_add, full, mul_one, mul_one, full]

end JointData
end Sic4.SIC
