import Sic4.ReciprocalRank

/-! Any matrix normal to one trace-one dyad gives a row of a
globally balanced symmetric array. The construction is uniform
over the ground field and uses no choice of a matrix inverse. -/

noncomputable section
namespace Sic4.Reciprocal
open Matrix
variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

def equilibrium (h : Label → Label → K) : Prop :=
  (∀ i j, h i j = h j i) ∧ (∀ i, h i i = 0) ∧
  ∀ i, Commute (R.P i) (∑ j, h i j • R.P j)

private def polar (P N E : MatK K) : MatK K :=
  (P*E).trace • N + (N*E).trace • P - P*E*N - N*E*P

private theorem dyad_sandwich (i : Label) (A : MatK K) :
    R.P i * A * R.P i = (A * R.P i).trace • R.P i := by
  rw [trace_mul_comm A, P, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    trace_vecMulVec, dotProduct_comm (R.u i)]

private theorem polar_right (P N : MatK K) (i : Label) :
    polar P N (R.P i) * R.P i = 0 := by
  unfold polar
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc,
    Matrix.mul_assoc P (R.P i) N, Matrix.mul_assoc P, R.dyad_sandwich,
    Matrix.mul_assoc N (R.P i) P, Matrix.mul_assoc N, R.dyad_sandwich,
    mul_smul_comm, mul_smul_comm, add_sub_cancel_right, sub_self]

private theorem polar_left (P N : MatK K) (i : Label) :
    R.P i * polar P N (R.P i) = 0 := by
  unfold polar
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, mul_smul_comm, mul_smul_comm,
    ← Matrix.mul_assoc (R.P i) (P * R.P i), ← Matrix.mul_assoc (R.P i) P,
    R.dyad_sandwich, ← Matrix.mul_assoc (R.P i) (N * R.P i), ← Matrix.mul_assoc (R.P i) N,
    R.dyad_sandwich, smul_mul_assoc, smul_mul_assoc, add_sub_cancel_left, sub_self]

private theorem cross_cycle (P E N F : MatK K) :
    (P * E * N * F).trace = (N * F * P * E).trace := by
  rw [Matrix.mul_assoc (P * E), trace_mul_comm (P * E), ← Matrix.mul_assoc]

private theorem polar_symmetric (P N E F : MatK K) :
    (polar P N E * F).trace = (polar P N F * E).trace := by
  simp only [polar, Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, trace_sub,
    trace_add, trace_smul, smul_eq_mul]
  rw [cross_cycle P E N F, cross_cycle N E P F]
  ring

private theorem normal_balance (i : Label) (N : MatK K)
    (l : R.P i * N = 0) (r : N * R.P i = 0) :
    Commute (R.P i) (∑ j, (N * R.P j).trace • R.P j) := by
  have h := R.scaled_coordinates N
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    R.tight R.forced_angle] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  show R.P i * _ = _ * R.P i
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    mul_smul_comm, smul_mul_assoc, l, r,
    Matrix.mul_one, Matrix.one_mul]

theorem equilibrium_row (i : Label) (N : MatK K) (l : R.P i * N = 0)
    (r : N * R.P i = 0) :
    ∃ h, R.equilibrium h ∧ ∀ j, h i j = (N * R.P j).trace := by
  let T (a : Label) := polar (R.P i) N (R.P a)
  refine ⟨fun a b => (T a * R.P b).trace, ⟨?_,?_,?_⟩,?_⟩
  · exact fun a b => polar_symmetric _ _ _ _
  · intro a
    simp only [T, R.polar_right, trace_zero]
  · intro a
    exact R.normal_balance a (T a) (R.polar_left _ _ a) (R.polar_right _ _ a)
  · intro j
    simp only [T, polar, R.P_idem, R.tr_P, r, l, trace_zero, zero_smul, one_smul,
      zero_mul, add_zero, sub_zero]

end Sic4.Reciprocal
