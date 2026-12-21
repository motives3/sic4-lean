import Sic4.Marked

/-! The third Gram moment as the overlap of two orthogonal projections
on the label space. No spectral decomposition is needed for these bounds. -/

noncomputable section
namespace Sic4
open Matrix
open scoped Matrix

abbrev LabelMat := Matrix Label Label ℂ

def squareProjection (Z : LabelMat) : LabelMat := Matrix.of fun i j => 2/5 * Z i j ^ 2
def linearBar (Z : LabelMat) : LabelMat := (1/5:ℂ) • Zᵀ

theorem projection_overlap_nonneg (P Q : LabelMat) (ph : Pᴴ=P) (qh : Qᴴ=Q)
    (pi : P*P=P) (qi : Q*Q=Q) : 0 ≤ (P*Q).trace.re := by
  let A := P * Q
  have ht : (Aᴴ * A).trace = (P * Q).trace := by
    unfold A
    rw [conjTranspose_mul, ph, qh, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ P P, pi, trace_mul_comm, ← Matrix.mul_assoc, qi, trace_mul_comm]
  rw [← ht, Matrix.trace, ← Complex.coe_reAddGroupHom, map_sum, Complex.coe_reAddGroupHom]
  apply Finset.sum_nonneg
  intro j _
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Complex.coe_reAddGroupHom, map_sum,
    Complex.coe_reAddGroupHom]
  apply Finset.sum_nonneg
  intro k _
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem projection_energy (Z : LabelMat) (hh : Zᴴ = Z) (ht : Z.trace = 15)
    (hs : Z * Z = (5:ℂ) • Z) (h2 : ∀ i j,
      (∑ k, Z i k ^ 2 * Z k j ^ 2) = 5/2 * Z i j ^ 2) :
    let P := squareProjection Z
    let L := linearBar Z
    Pᴴ=P ∧ P*P=P ∧ Lᴴ=L ∧ L*L=L ∧ L.trace=3 ∧
    0 ≤ (P*L).trace.re ∧ (P*L).trace.re ≤ 3 := by
  intro P L
  have rev (i j : Label) : star (Z i j) = Z j i := by
    rw [← Matrix.conjTranspose_apply, hh]
  have ph : Pᴴ = P := by
    ext i j
    simp only [P,squareProjection,conjTranspose_apply,of_apply,StarMul.star_mul,star_pow,rev]
    norm_num
    ring
  have pi : P*P=P := by
    ext i j
    simp only [P,squareProjection,Matrix.mul_apply,of_apply]
    have hh' (k : Label) : 2/5 * Z i k ^ 2 * (2/5 * Z k j ^ 2) =
        (2/5)^2 * (Z i k^2*Z k j^2) := by ring
    simp only [hh',← Finset.mul_sum,h2]
    ring
  have lh : Lᴴ = L := by
    ext i j
    simp only [L,linearBar,conjTranspose_apply,Matrix.smul_apply,transpose_apply,smul_eq_mul,
      StarMul.star_mul,rev]
    norm_num
    ring
  have li : L*L=L := by
    unfold L linearBar
    rw [smul_mul_assoc, mul_smul_comm, ← transpose_mul, hs, transpose_smul,
      smul_smul, smul_smul]
    norm_num
  have lt : L.trace = 3 := by
    unfold L linearBar
    rw [trace_smul, trace_transpose, ht, smul_eq_mul]
    norm_num
  refine ⟨ph,pi,lh,li,lt,projection_overlap_nonneg P L ph lh pi li,?_⟩
  have h := projection_overlap_nonneg (1-P) L (by rw [conjTranspose_sub,ph,conjTranspose_one])
    lh (by rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,pi,sub_self,sub_zero]) li
  rw [Matrix.sub_mul,one_mul,trace_sub,lt,Complex.sub_re] at h
  norm_num at h
  linarith

theorem projection_trace (Z : LabelMat) :
    (squareProjection Z * linearBar Z).trace =
      (2/25 : ℂ) * ∑ i, ∑ j, Z i j ^ 3 := by
  simp only [trace,diag_apply,Matrix.mul_apply,squareProjection,linearBar,of_apply,
    Matrix.smul_apply,smul_eq_mul,transpose_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Sic4
