import Sic4.Cartan

/-! A pair of different unit dyads has a one-dimensional common tangent
space. This proof works in the geometric residue field at three. -/

noncomputable section
namespace Sic4.Reciprocal
open Matrix Finset

variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

private theorem sandwich_eq (i : Label) (A : MatK K) :
    R.P i * A * R.P i = (R.P i * A).trace • R.P i := by
  rw [P, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    trace_vecMulVec, dotProduct_comm (R.u i)]

private theorem triple_sandwich (i j : Label) (h : i ≠ j) :
    R.P i * R.P j * R.P i = c • R.P i := by
  rw [R.sandwich_eq, R.tr_pair, if_neg h]

private theorem corner (i j : Label) (h : i ≠ j) (X : MatK K) :
    c • (R.P i * X * R.P j) = (R.P i * X * R.P j).trace • (R.P i * R.P j) := by
  calc
    _ = R.P i * X * (R.P j * R.P i * R.P j) := by
      rw [R.triple_sandwich _ _ h.symm, mul_smul_comm]
    _ = R.P i * (X * R.P j) * R.P i * R.P j := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [R.sandwich_eq, smul_mul_assoc, Matrix.mul_assoc (R.P i) X]

private theorem double_corner (i j : Label) (h : i ≠ j) (X : MatK K)
    (hi : R.P i * X + X * R.P i = X) (hj : R.P j * X + X * R.P j = X)
    (hz : R.P i * X * R.P i = 0) :
    R.P i * R.P j * X + X * R.P j * R.P i = c • X := by
  let P := R.P i
  let Q := R.P j
  have pq : P * Q * P = c • P := R.triple_sandwich i j h
  have f : P * Q * X * P + P * X * Q * P = 0 := by
    have e : P * (Q * X + X * Q) * P = 0 := by rw [hj]; exact hz
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using e
  change P * Q * X + X * Q * P = c • X
  calc
    _ = P * Q * (P * X + X * P) + (P * X + X * P) * Q * P := by rw [hi]
    _ = (P * Q * P * X + X * (P * Q * P)) + (P * Q * X * P + P * X * Q * P) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    _ = _ := by rw [f, add_zero, pq, smul_mul_assoc, mul_smul_comm, ← smul_add, hi]

theorem common_tangent (i j : Label) (h : i ≠ j) (X : MatK K)
    (hi : R.P i * X + X * R.P i = X) (hj : R.P j * X + X * R.P j = X)
    (hz : (R.P i * X).trace = 0) :
    ∃ z : K, X = z • (R.P i * R.P j - R.P j * R.P i) := by
  let P := R.P i
  let Q := R.P j
  have hz' : P * X * P = 0 := by
    unfold P
    rw [R.sandwich_eq,hz,zero_smul]
  have sum : P * X * Q + Q * X * P = (1-c) • X := by
    have eq : P * X * Q + Q * X * P + (P * Q * X + X * Q * P) = X := by
      calc
        _ = P * (Q * X + X * Q) + (Q * X + X * Q) * P := by
          simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
          abel
        _ = X := by rw [hj,hi]
    rw [R.double_corner i j h X hi hj hz'] at eq
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq eq
  have rev : (Q * X * P).trace = -(P * X * Q).trace := by
    have e : ((Q * X + X * Q)*P).trace = 0 := by rw [hj, trace_mul_comm]; exact hz
    rw [Matrix.add_mul,trace_add,trace_mul_cycle X Q P] at e
    exact eq_neg_of_add_eq_zero_left e
  have e := congrArg (fun M : MatK K => c • M) sum.symm
  dsimp only at e
  rw [smul_smul,smul_add,R.corner i j h,R.corner j i h.symm,rev,neg_smul,← sub_eq_add_neg,
    ← smul_sub] at e
  have ne := mul_ne_zero R.angle_ne_zero (sub_ne_zero.mpr (Ne.symm R.ne))
  refine ⟨(P*X*Q).trace / (c*(1-c)),?_⟩
  apply smul_right_injective (MatK K) ne
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ ne]
  exact e

end Sic4.Reciprocal
