import Sic4.Compression
import Sic4.TraceGram
import Sic4.HarmonicTrace

/-! The sharper lower bound from the (4,2) harmonic and compression. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Matrix

variable (S : SIC) (a : Label)

theorem compression_bound :
    let P := squareProjection (S.Z a)
    (P * Pᵀ).trace.re ≤ 6 - 2 * S.angleTrace a + S.angleTrace a ^ 2 := by
  intro P
  let L := linearBar (S.Z a)
  have ht : (S.Z a).trace = 15 := S.Z_trace_sum a
  have pt : P.trace = 6 := by
    have d : P.trace = (2/5:ℂ) * (S.Z a).trace := by
      rw [trace,trace,mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [P,squareProjection,diag_apply,of_apply,S.Z_diag]
      split <;> norm_num
    rw [d,ht]
    norm_num
  have pl : P*Lᵀ=0 := by
    ext i j
    simp only [P, L, linearBar, squareProjection, Matrix.mul_apply, transpose_apply,
      of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have eq (k : Label) : (2/5:ℂ) * S.Z a i k ^ 2 * (1/5 * S.Z a k j) =
        2/25 * (S.Z a i k ^ 2 * S.Z a k j) := by ring
    simp only [eq,← mul_sum,S.Z_tensor_mixed,mul_zero]
  have ll : Lᵀ*L=0 := by
    ext i j
    simp only [L, linearBar, Matrix.mul_apply, transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have eq (k : Label) : (1/5:ℂ) * S.Z a i k * (1/5 * S.Z a j k) =
        1/25 * (S.Z a i k * S.Z a j k) := by ring
    simp only [eq,← mul_sum,S.Z_bilinear,mul_zero]
  obtain ⟨ph,pi,lh,li,_⟩ :=
    projection_energy _ (S.Z_hermitian a) ht (S.Z_square a) (S.Z_tensor a)
  obtain ⟨X,B,xh,cross,tr,diag⟩ := compressed_overlap P L ph lh pi li pt pl ll
  have k := trace_transpose_bound X xh
  have b := gram_trace_bound B
  rw [cross,diag] at k
  rw [tr] at b
  change _ ≤ 6 - 2 * (P*L).trace.re + (P*L).trace.re ^ 2
  norm_num [Complex.mul_re] at k
  linarith

theorem compressed_quadratic :
    0 ≤ 7 * S.angleTrace a ^ 2 + 15 * S.angleTrace a - 6 := by
  have b := S.compression_bound a
  dsimp only at b
  linarith [S.harmonic_trace_bound a]

theorem J_compressed_lower :
    Real.sqrt 5 * (16 * (Real.sqrt 393 - 15) / 7 - 66) ≤ S.J a := by
  have b := S.compressed_quadratic a
  have t := (S.angleTrace_range a).1
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 393)
  have f : Real.sqrt 393 ≤ 14 * S.angleTrace a + 15 := by
    by_contra! h
    have d := pow_lt_pow_left₀ h (by linarith) (by decide : (2:ℕ) ≠ 0)
    nlinarith
  rw [S.J_trace a]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith

end Sic4.SIC
