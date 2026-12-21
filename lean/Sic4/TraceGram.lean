import Sic4.ProjectionEnergy

/-! Two trace estimates. The Gram estimate is the sum of the squares of
the two-by-two minors, with the factor two from ordering the rows. -/

noncomputable section
namespace Sic4
open Matrix Finset

private theorem minor_identity (a b c d : ℂ) :
    Complex.normSq (a*d - b*c) =
      Complex.normSq a * Complex.normSq d + Complex.normSq b * Complex.normSq c -
        2 * ((star a * b) * (star d * c)).re := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem gram_entry_bound (B : LabelMat) (i j : Label) :
    (((Bᴴ * B) i j) * ((Bᴴ * B) j i)).re ≤
      ((Bᴴ * B) i i).re * ((Bᴴ * B) j j).re := by
  have diag (x : Label) : ((Bᴴ * B) x x).re = ∑ k, Complex.normSq (B k x) := by
    rw [Matrix.mul_apply, ← Complex.coe_reAddGroupHom, map_sum]
    apply sum_congr rfl
    intro k _
    rw [Complex.coe_reAddGroupHom, Matrix.conjTranspose_apply, mul_comm, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re]
  have off : (((Bᴴ * B) i j) * ((Bᴴ * B) j i)).re =
      ∑ k, ∑ l, ((star (B k i) * B k j) * (star (B l j) * B l i)).re := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_mul, mul_sum,
      ← Complex.coe_reAddGroupHom, map_sum]
    rw [sum_comm]
  have minor : 0 ≤ ∑ k, ∑ l, Complex.normSq (B k i * B l j - B k j * B l i) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [minor_identity, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at minor
  rw [off, diag, diag]
  linarith

theorem gram_trace_bound (B : LabelMat) :
    ((Bᴴ * B)*(Bᴴ * B)).trace.re ≤ ((Bᴴ * B).trace.re)^2 := by
  rw [sq]
  simp only [Matrix.trace, Matrix.diag_apply, ← Complex.coe_reAddGroupHom, map_sum]
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [Matrix.mul_apply, map_sum, mul_sum]
  exact sum_le_sum fun j _ => gram_entry_bound B i j

theorem trace_transpose_bound (X : LabelMat) (h : Xᴴ = X) :
    (X * Xᵀ).trace.re ≤ (X*X).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ← Complex.coe_reAddGroupHom, map_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have star_eq : X j i = star (X i j) := by rw [← Matrix.conjTranspose_apply, h]
  rw [star_eq, Complex.coe_reAddGroupHom,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.mul_re, Complex.normSq_apply]
  linarith [sq_nonneg (X i j).im]

end Sic4
