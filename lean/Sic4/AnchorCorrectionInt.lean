import Sic4.AnchorCorrectionTrunc
import Sic4.AnchorErrorsLimbs

/-! The reference kernel tests in integer form. The preconditioner has
42 fractional bits. The rounded table carries 160 bits and the common
denominator 4^11, so the two residuals have denominators 2^224 and 2^264. -/

namespace Sic4.Anchor.Correction
open Finset Matrix Link.WalshCheck

set_option exponentiation.threshold 600

variable {I J L P T : Type*}

def rowNumerator (c : T → I → R) (d : I → ℤ) : Matrix T I ℤ :=
  Matrix.of fun r i => truncate160 (c r i) * d i

noncomputable def dyad (e : ℕ) (X : Matrix I J ℤ) : Matrix I J ℝ :=
  Matrix.of fun i j => (X i j : ℝ) / 2^e

theorem dyad_rows (c : T → I → R) (d : I → ℤ) :
    truncatedRows c d = dyad 182 (rowNumerator c d) := by
  ext i j
  simp only [truncatedRows, rowNumerator, dyad, Matrix.of_apply, Int.cast_mul]
  ring

theorem dyad_mul [Fintype L] (a b : ℕ) (U : Matrix I L ℤ) (V : Matrix L J ℤ) :
    dyad a U * dyad b V = dyad (a+b) (U * V) := by
  ext i j
  simp only [dyad,Matrix.mul_apply,Matrix.of_apply,Int.cast_sum,Int.cast_mul,
    pow_add,sum_div,mul_div_mul_comm]

theorem dyad_sq [Fintype I] [Fintype J] (e : ℕ) (U : Matrix I J ℤ) :
    sq (dyad e U) = (Round.kernelGram U : ℝ) / 2^(e*2) := by
  simp only [dyad,sq,Round.kernelGram,Matrix.of_apply,Int.cast_sum,Int.cast_pow,
    div_pow,pow_mul,sum_div]

theorem dyad_pivots (e : ℕ) (U : Matrix T I ℤ) (pivot : T ↪ I) :
    (dyad e U).submatrix id pivot = dyad e (U.submatrix id pivot) := rfl

variable [Fintype T] [DecidableEq T]

def residual (pivot : T ↪ I) (X : Matrix T T ℤ) (N : Matrix T I ℤ) : Matrix T T ℤ :=
  X * N.submatrix id pivot - Matrix.diagonal (fun _ => 2^224)

theorem dyad_residual (pivot : T ↪ I) (X : Matrix T T ℤ) (N : Matrix T I ℤ) :
    dyad 42 X * (dyad 182 N).submatrix id pivot - 1 = dyad 224 (residual pivot X N) := by
  rw [dyad_pivots, dyad_mul]
  ext i j
  by_cases e : i = j
  · subst j
    simp [dyad,residual]
    ring
  · simp [dyad,residual, e]

omit [DecidableEq T] in
theorem dyad_length (X : Matrix T T ℤ) (h : Round.kernelGram X ≤ 2^124) :
    sq (dyad 42 X) ≤ 2^40 := by
  rw [dyad_sq]
  have z : (Round.kernelGram X : ℝ) ≤ 2^124 := by exact_mod_cast h
  linarith only [z]

theorem dyad_error (pivot : T ↪ I) (X : Matrix T T ℤ) (N : Matrix T I ℤ)
    (h : Round.kernelGram (residual pivot X N) ≤ 2^444) :
    sq (dyad 42 X * (dyad 182 N).submatrix id pivot - 1) ≤ 1 / 16 := by
  rw [dyad_residual,dyad_sq]
  have z : (Round.kernelGram (residual pivot X N) : ℝ) ≤ 2^444 := by exact_mod_cast h
  linarith only [z]

variable [Fintype I] [Fintype J]

omit [DecidableEq T] in
theorem dyad_null (X : Matrix T T ℤ) (N : Matrix T I ℤ) (Y : I → J → ℤ)
    (h : Round.kernelGram (X * N * Matrix.of Y) ≤ 2^474) :
    sq (dyad 42 X * dyad 182 N * dyad 40 (Matrix.of Y)) ≤ 1 / 2^54 := by
  rw [dyad_mul,dyad_mul,dyad_sq]
  have z : (Round.kernelGram (X * N * Matrix.of Y) : ℝ) ≤ 2^474 := by exact_mod_cast h
  linarith only [z]

/-- Every arithmetic inequality here is an integer comparison. The semantic
conditions still require the reference evaluation, coverage and rank. -/
structure KernelCheck (T : Type*) [Fintype T] [DecidableEq T]
    (V : Matrix I L ℂ) (F₀ : Matrix I P ℂ) (d : I → ℤ) (Y : I → J → ℤ) where
  row : T → L ⊕ L
  pivot : T ↪ I
  c : T → I → R
  X : Matrix T T ℤ
  cov : covers V F₀
  rankV : (parts V).rank ≤ Fintype.card T
  size : Fintype.card T * Fintype.card I ≤ 2^20
  rows : ∀ r i, parts V (row r) i = evalR (c r i) / 4^11
  bound : ∀ r i, bounded (c r i)
  scale : ∀ i, |d i| ≤ 2^16
  length : Round.kernelGram X ≤ 2^124
  defect : Round.kernelGram (residual pivot X (rowNumerator c d)) ≤ 2^444
  null : Round.kernelGram (X * rowNumerator c d * Matrix.of Y) ≤ 2^474

variable [DecidableEq I]

theorem KernelCheck.exact {V : Matrix I L ℂ} {F₀ : Matrix I P ℂ}
    {d : I → ℤ} {Y : I → J → ℤ} (e : KernelCheck T V F₀ d Y)
    (small : Round.kernelGram Y ≤ (40 * 2^40)^2) :
    ∃ K : I → J → ℝ, (∀ j p, ∑ i, (((d i : ℝ) * K i j : ℝ) : ℂ) * F₀ i p = 0) ∧
      Round.rect (K - Round.mat40 Y) ≤ 1 / 2^50 := by
  have b := dyad_error _ _ _ e.defect
  have u := dyad_null _ _ _ e.null
  rw [← dyad_rows] at b u
  obtain ⟨K,hK,hs⟩ := correct_for_dyadic V F₀ e.cov d e.row e.pivot e.c
    (dyad 42 e.X) (dyad 40 (Matrix.of Y)) e.rankV e.size e.rows e.bound e.scale
    (dyad_length _ e.length) (Round.kernel_bound Y small) b u
  exact ⟨K,hK,hs⟩

end Sic4.Anchor.Correction
