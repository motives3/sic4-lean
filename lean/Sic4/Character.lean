import Sic4.Basic

/-! A trace identity for permutations of SIC projectors. -/

noncomputable section
namespace Sic4

open Matrix
open scoped Matrix

def fixed (σ : Equiv.Perm Label) : Finset Label :=
  Finset.univ.filter fun i => σ i = i

theorem fixed_sum (σ : Equiv.Perm Label) :
    (∑ i, if σ i = i then (1 : ℂ) else 0) = ((fixed σ).card : ℂ) := by
  simp only [Finset.sum_boole, fixed]

namespace SIC
variable (S : SIC)

theorem sum_tr (A : Mat) : (∑ i, (A * S.P i).trace) = 4 * A.trace := by
  rw [← trace_sum, ← Finset.mul_sum, S.tight, mul_smul_comm, mul_one, trace_smul, smul_eq_mul]

/-- Bilinear second moment, obtained from the expansion in the projector basis. -/
theorem second_moment (A B : Mat) :
    5 * (∑ i, (A * S.P i).trace * (B * S.P i).trace) =
      4 * (A * B).trace + 4 * A.trace * B.trace := by
  have h := congrArg (fun X : Mat => (B * X).trace) (S.coordinates A)
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul] at h
  rw [trace_mul_comm B A] at h
  rw [← h, mul_comm (4 : ℂ) A.trace, mul_assoc A.trace, ← S.sum_tr B]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem product_entry (A B : Mat) (i : Label) :
    (A * S.P i).trace * (B * S.P i).trace =
      (A * S.P i * B * S.P i).trace := by
  rw [Matrix.mul_assoc A (S.P i) B, Matrix.mul_assoc, sandwich, mul_smul_comm,
    trace_smul, smul_eq_mul, trace_mul_comm (S.P i) B, mul_comm]

/-- The character argument works with any inverse pair, including nonunitary lifts. -/
theorem fixed_trace (U V : Mat) (σ : Equiv.Perm Label)
    (inv : U * V = 1) (act : ∀ i, U * S.P i * V = S.P (σ i)) :
    ((fixed σ).card : ℂ) = U.trace * V.trace := by
  have term (i : Label) :
      5 * ((U * S.P i).trace * (V * S.P i).trace) =
        1 + 4 * (if σ i = i then (1 : ℂ) else 0) := by
    rw [S.product_entry, act, tr_pair]
    split <;> norm_num
  have h := S.second_moment U V
  rw [inv, trace_one, Finset.mul_sum] at h
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, fixed_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Label, Fintype.card_fin] at h
  push_cast at h
  linear_combination h / 4

/-- A unitary symmetry fixes exactly the squared modulus of its trace in labels. -/
theorem fixed_normSq (U : Mat) (σ : Equiv.Perm Label)
    (unitary : U * Uᴴ = 1) (act : ∀ i, U * S.P i * Uᴴ = S.P (σ i)) :
    ((fixed σ).card : ℝ) = Complex.normSq U.trace := by
  have h := S.fixed_trace U Uᴴ σ unitary act
  rw [trace_conjTranspose, Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

end SIC
end Sic4
