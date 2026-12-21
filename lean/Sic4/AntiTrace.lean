import Sic4.Character
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! Character of a transpose action on the space of line projectors. -/
namespace Sic4.SIC
open Matrix
open scoped Matrix

private theorem anti_single (U V : Mat) (a b : Fin 4) :
    (U * (Matrix.single a b (1:ℂ))ᵀ * V) a b = U a b * V a b := by
  simp [Matrix.mul_apply, Matrix.single, ite_and]

private theorem anti_coefficient (S : SIC) (σ : Equiv.Perm Label) (i : Label)
    (ht : (S.P (σ i)).trace = 1) :
    (∑ a, ∑ b, ((5 * S.P i b a - (if a=b then (1:ℂ) else 0)) / 4) * S.P (σ i) a b) =
      if σ i = i then 1 else 0 := by
  have term (a b : Fin 4) :
      ((5 * S.P i b a - (if a=b then (1:ℂ) else 0)) / 4) * S.P (σ i) a b =
        (5 * (S.P (σ i) a b * S.P i b a) - (if a=b then S.P (σ i) a b else 0)) / 4 := by
    split <;> ring
  have eq : ((5 * (S.P (σ i) * S.P i).trace - (S.P (σ i)).trace) / 4) =
      if σ i = i then 1 else 0 := by
    rw [ht, S.tr_pair]
    split <;> norm_num
  refine Eq.trans ?_ eq
  simp only [term, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.trace, diag_apply, Matrix.mul_apply]

/-- The trace of X ↦ U Xᵀ V counts its fixed labels. For an antiunitary
lift, setting V = Uᴴ gives the trace of the square of the lift. -/
theorem anti_trace (S : SIC) (U V : Mat) (σ : Equiv.Perm Label) (inv : U * V = 1)
    (act : ∀ i, U * (S.P i)ᵀ * V = S.P (σ i)) :
    ((fixed σ).card : ℂ) = (U * Vᵀ).trace := by
  have ht (i : Label) : (S.P (σ i)).trace = 1 := by
    rw [← act, trace_mul_cycle, Matrix.mul_eq_one_comm.mp inv, one_mul, trace_transpose, S.tr_P]
  have entry (a b : Fin 4) :
      (∑ i, ((5 * S.P i b a - (if a=b then (1:ℂ) else 0)) / 4) * S.P (σ i) a b) =
        U a b * V a b := by
    have tr : (Matrix.single a b (1:ℂ)).trace = if a=b then 1 else 0 := by
      split
      · subst b; simp
      · rename_i h; exact trace_single_eq_of_ne a b 1 h
    have he := congrArg (fun M : Mat => (U * Mᵀ * V) a b) (S.coordinates (Matrix.single a b 1))
    simpa only [transpose_sum, transpose_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, act, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_single_mul,
      one_mul, tr, anti_single] using he
  symm
  rw [← fixed_sum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, ← entry]
  rw [Finset.sum_comm]
  conv =>
    lhs
    arg 2
    ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact S.anti_coefficient σ i (ht i)

end Sic4.SIC
