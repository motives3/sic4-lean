import Sic4.ProjectedDef

/-! First and second tensor moments of the projected Gram matrix. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Matrix

variable (S : SIC)

private theorem q5 : (Real.sqrt 5 : ℂ)^2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)

private theorem adj_overlap (x z : Vec) : star (overlap x z) = overlap z x := by
  rw [overlap, overlap, ← Matrix.star_dotProduct]

private theorem dephase_column (a i : Label) (hi : i ≠ a) :
    overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v a) = (Real.sqrt 5 : ℂ)/5 := by
  rw [← adj_overlap, S.dephase_row _ _ hi]
  simp [Complex.star_def]

@[simp] theorem y_mark (a : Label) : S.y a a = 0 := if_pos rfl

theorem y_orthogonal (a i : Label) :
    overlap ((S.dephaseAt a).v a) (S.y a i) = 0 := by
  by_cases e : i = a
  · rw [e, y_mark, overlap, dotProduct_zero]
  let T := S.dephaseAt a
  rw [y, if_neg e, overlap, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  change (1/2:ℂ) * ((Real.sqrt 5 : ℂ) * overlap (T.v a) (T.v i) - overlap (T.v a) (T.v a)) = 0
  rw [S.dephase_row a i e, T.unit]
  linear_combination q5/10

theorem y_orthogonal' (a i : Label) :
    overlap (S.y a i) ((S.dephaseAt a).v a) = 0 := by
  rw [← adj_overlap, S.y_orthogonal, star_zero]

theorem Z_first (a i : Label) : S.Z a a i = 0 := by
  rw [Z, Matrix.of_apply, y_mark, overlap, star_zero, zero_dotProduct]

theorem Z_last (a i : Label) : S.Z a i a = 0 := by
  rw [Z, Matrix.of_apply, y_mark, overlap, dotProduct_zero]

theorem Z_star (a i j : Label) : star (S.Z a i j) = S.Z a j i := adj_overlap _ _

theorem Z_hermitian (a : Label) : (S.Z a)ᴴ = S.Z a := by
  ext i j
  exact S.Z_star a j i

theorem Z_right (a i j : Label) : S.Z a i j =
    ((Real.sqrt 5 : ℂ)/2) * overlap (S.y a i) ((S.dephaseAt a).v j) := by
  by_cases e : j = a
  · rw [e, Z_last, S.y_orthogonal', mul_zero]
  change overlap (S.y a i) (S.y a j) = _
  conv => lhs; rhs; unfold y
  rw [if_neg e, overlap, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← overlap, ← overlap, S.y_orthogonal']
  ring

theorem Z_left (a i j : Label) : S.Z a i j =
    ((Real.sqrt 5 : ℂ)/2) * overlap ((S.dephaseAt a).v i) (S.y a j) := by
  rw [← S.Z_star a j i, S.Z_right, StarMul.star_mul, adj_overlap]
  simp [Complex.star_def, mul_comm]

theorem Z_dephased (a i j : Label) (hi : i ≠ a) (hj : j ≠ a) :
    1 + 4*S.Z a i j = 5 * overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j) := by
  rw [Z_left, y, if_neg hj, overlap, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← overlap, ← overlap, S.dephase_column _ _ hi]
  linear_combination (overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j) - 1/5)*q5

theorem Z_diag (a i : Label) : S.Z a i i = if i=a then 0 else 1 := by
  split
  · rename_i h
    rw [h, Z_first]
  · rename_i h
    have e := S.Z_dephased a i i h h
    rw [(S.dephaseAt a).unit] at e
    linear_combination e/4

/-- This relation also holds if the two unmarked indices coincide. -/
theorem Z_phase_unmarked (a i j : Label) (hi : i ≠ a) (hj : j ≠ a) :
    1+4*S.Z a i j = (Real.sqrt 5 : ℂ)*S.markedPhase a i j := by
  let T := S.dephaseAt a
  have eq : S.triple a i j = T.triple a i j :=
    (S.equivalentVia_iff_triple T 1 a).mp (S.dephase_equivalent a) i j
  rw [S.Z_dephased _ _ _ hi hj, markedPhase, eq, triple, S.dephase_row _ _ hi,
    S.dephase_column _ _ hj]
  linear_combination -(overlap (T.v i) (T.v j) * ((Real.sqrt 5 : ℂ)^2 + 5)/5)*q5

theorem Z_phase (a i j : Label) (hi : i ≠ a) (hj : j ≠ a) (_hne : i ≠ j) :
    1+4*S.Z a i j = (Real.sqrt 5 : ℂ)*S.markedPhase a i j :=
  S.Z_phase_unmarked a i j hi hj

theorem first_moment (x z : Vec) :
    (∑ k, overlap x (S.v k) * overlap (S.v k) z) = 4 * overlap x z := by
  let A := vecMulVec z (star x)
  have tr : A.trace = overlap x z := by
    unfold A
    rw [trace_vecMulVec, dotProduct_comm, overlap]
  have term (k : Label) : (A*S.P k).trace = overlap x (S.v k) * overlap (S.v k) z := by
    unfold A P overlap
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm z]
  simp only [← term, S.sum_tr, tr]

theorem Z_square (a : Label) : S.Z a * S.Z a = (5:ℂ) • S.Z a := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have term (k : Label) : S.Z a i k * S.Z a k j =
      (5/4:ℂ) * (overlap (S.y a i) ((S.dephaseAt a).v k) *
        overlap ((S.dephaseAt a).v k) (S.y a j)) := by
    rw [S.Z_right a i k, S.Z_left a k j, mul_mul_mul_comm, ← sq, div_pow, q5]
    norm_num
  rw [sum_congr rfl (fun k _ => term k), ← mul_sum, (S.dephaseAt a).first_moment,
    Z, Matrix.of_apply]
  ring

theorem Z_tensor (a i j : Label) :
    (∑ k, S.Z a i k ^ 2 * S.Z a k j ^ 2) = 5/2 * S.Z a i j ^ 2 := by
  have term (k : Label) : S.Z a i k^2 * S.Z a k j^2 =
      (25/16:ℂ) * (overlap (S.y a i) ((S.dephaseAt a).v k)^2 *
        star (overlap (S.y a j) ((S.dephaseAt a).v k)^2)) := by
    rw [star_pow, adj_overlap, S.Z_right a i k, S.Z_left a k j, mul_pow, mul_pow,
      mul_mul_mul_comm, div_pow, q5]
    norm_num
  rw [sum_congr rfl (fun k _ => term k), ← mul_sum, (S.dephaseAt a).square_moment,
    Z, Matrix.of_apply]
  ring

end Sic4.SIC
