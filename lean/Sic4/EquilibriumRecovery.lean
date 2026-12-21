import Sic4.CommonTangent
import Sic4.EquilibriumRows
import Sic4.CartanScale

/-! Reconstruction from symmetric equilibrium arrays. No group hypothesis. -/

noncomputable section
namespace Sic4.Reciprocal
open Matrix Finset

variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

private theorem test_tangent (i : Label) (w : Label → K)
    (norm : ∑ j, w j = 0) (zero : w i = 0)
    (eq : ∀ h, R.equilibrium h → ∑ j, h i j * w j = 0) :
    let X := ∑ j, w j • R.P j
    R.P i * X + X * R.P i = X ∧ (R.P i * X).trace = 0 := by
  intro X
  have tr : (R.P i * X).trace = 0 := by
    rw [trace_mul_comm]
    unfold X
    rw [R.tr_combination_pair,norm,zero,mul_zero,mul_zero,add_zero]
  have z : R.P i * X * R.P i = 0 := by
    rw [P, vecMulVec_mul, vecMulVec_mul_vecMulVec]
    rw [P,vecMulVec_mul,trace_vecMulVec,dotProduct_comm (R.u i)] at tr
    rw [vecMulVec_smul,tr,zero_smul]
  let Q : MatK K := 1 - R.P i
  have ql : R.P i * Q = 0 := by unfold Q; rw [Matrix.mul_sub, mul_one, R.P_idem, sub_self]
  have qr : Q * R.P i = 0 := by unfold Q; rw [Matrix.sub_mul, one_mul, R.P_idem, sub_self]
  have test (M : MatK K) : (Q*X*Q*M).trace = 0 := by
    let N := Q*M*Q
    have nl : R.P i * N = 0 := by
      unfold N
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ql,zero_mul,zero_mul]
    have nr : N * R.P i = 0 := by unfold N; rw [Matrix.mul_assoc,qr,mul_zero]
    obtain ⟨h,hh,hn⟩ := R.equilibrium_row i N nl nr
    have k := eq h hh
    simp only [hn] at k
    rw [Matrix.mul_assoc (Q*X) Q M, trace_mul_comm (Q*X) (Q*M), ← Matrix.mul_assoc (Q*M) Q X]
    change (N*X).trace = 0
    simp only [X,Matrix.mul_sum,mul_smul_comm,trace_sum,trace_smul,smul_eq_mul]
    simpa only [mul_comm] using k
  have corner : Q*X*Q = 0 := by
    have e := R.scaled_coordinates (Q*X*Q)
    have t : (Q*X*Q).trace = 0 := by simpa using test 1
    simp only [test,t,mul_zero,sub_zero,zero_smul,sum_const_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr (Ne.symm R.ne))
  refine ⟨?_,tr⟩
  unfold Q at corner
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,Matrix.sub_mul,z,sub_zero] at corner
  exact (sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using corner :
    X - (R.P i * X + X * R.P i) = 0)).symm

theorem equilibrium_line (v : Label → Label → Label → K)
    (cyc : ∀ i j k, v i j k = v j k i)
    (sw : ∀ i j k, v i j k = -v i k j)
    (diag : ∀ i k, v i i k = 0)
    (norm : ∀ i j, ∑ k, v i j k = 0)
    (eq : ∀ h, R.equilibrium h → ∀ i j, ∑ k, h i k * v i j k = 0) :
    ∃ z : K, ∀ i j k, v i j k = z * R.cartan i j k := by
  apply R.row_scale v cyc sw diag
  intro i j ij
  let X := ∑ k, v i j k • R.P k
  obtain ⟨hi,hz⟩ := R.test_tangent i (v i j) (norm i j)
    (by rw [cyc,cyc,diag]) (fun h hh => eq h hh i j)
  have he (h) (hh : R.equilibrium h) : ∑ k, h j k * v i j k = 0 := by
    have t (k) : v i j k = -v j i k := by rw [cyc i j k,sw]
    simp only [t,mul_neg,sum_neg_distrib,eq h hh j i,neg_zero]
  have hj := (R.test_tangent j (v i j) (norm i j)
    (by rw [cyc,diag]) he).1
  obtain ⟨z,e⟩ := R.common_tangent i j ij X hi hj hz
  have ne := sub_ne_zero.mpr (Ne.symm R.ne)
  refine ⟨z / (1-c),fun k => ?_⟩
  have t := R.tr_combination_pair (v i j) k
  rw [norm, mul_zero, zero_add] at t
  change (X*R.P k).trace = _ at t
  rw [e,smul_mul_assoc,trace_smul,smul_eq_mul,← R.cartan_trace] at t
  rw [div_mul_eq_mul_div,eq_div_iff ne,mul_comm]
  exact t.symm

theorem cartan_balanced (h : Label → Label → K) (hh : R.equilibrium h)
    (i j : Label) : (∑ k, h i k * R.cartan i j k) = 0 := by
  let A := ∑ k, h i k • R.P k
  have comm : R.P i * A = A * R.P i := hh.2.2 i
  have e : ((R.P i * A - A * R.P i)*R.P j).trace = 0 := by
    rw [comm,sub_self,zero_mul,trace_zero]
  have s : (∑ k, h i k * R.cartan i k j) = 0 := by
    simp only [A,Matrix.mul_sum, Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,
      Matrix.sub_mul,trace_sub,trace_sum,trace_smul,smul_eq_mul] at e
    simpa only [R.cartan_trace,Matrix.sub_mul,trace_sub,mul_sub,sum_sub_distrib] using e
  simp only [R.cartan_swap i j,mul_neg,sum_neg_distrib,s,neg_zero]

theorem equilibrium_recovery (S : Reciprocal K c)
    (incl : ∀ h, R.equilibrium h → S.equilibrium h) :
    gaugeRelated R.gram S.gram ∨ gaugeRelated R.gram (fun i j => S.gram j i) := by
  have zero (i k) : S.cartan i i k = 0 := by
    rw [S.cartan_trace,sub_self,zero_mul,trace_zero]
  have norm (i j) : ∑ k, S.cartan i j k = 0 := by
    simp only [S.cartan_trace]
    rw [S.sum_tr S.forced_angle,trace_sub,trace_mul_comm,sub_self,mul_zero]
  obtain ⟨z,hz⟩ := R.equilibrium_line S.cartan S.cartan_cycle S.cartan_swap zero norm
    (fun h hh => S.cartan_balanced h (incl h hh))
  exact R.cartan_recovery S z hz

end Sic4.Reciprocal
