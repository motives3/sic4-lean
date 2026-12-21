import Sic4.Involution

/-! The two eight-element halves of a free involution. No choice of a
basis of either eigenspace or square-root branch enters the count. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {W : Mat} {σ : Equiv.Perm Label}

def signHalf (W : Mat) (q : ℂ) (i : Label) : ℂ := q * (W * S.P i).trace

def halfLabels (W : Mat) (q ε : ℂ) : Finset Label :=
  Finset.univ.filter fun i => S.signHalf W q i = ε

theorem involution_trace_zero (comm : ∀ i, W * S.P i = S.P (σ i) * W)
    (hw : W * W = 1) (free : ∀ i, σ i ≠ i) : W.trace = 0 := by
  have act (i : Label) : W * S.P i * W = S.P (σ i) := by
    rw [comm, Matrix.mul_assoc, hw, mul_one]
  have h := S.fixed_trace W W σ hw act
  have he : fixed σ = ∅ := by ext i; simp [fixed, free i]
  rw [he, Finset.card_empty, Nat.cast_zero, ← sq] at h
  exact sq_eq_zero_iff.mp h.symm

private theorem half_sum (ht : W.trace = 0) (q : ℂ) (ε : ℂ) (he : ε^2 = 1)
    (hs : ∀ i, S.signHalf W q i ^ 2 = 1) :
    (∑ i ∈ S.halfLabels W q ε, S.P i) = (2:ℂ) • (1:Mat) + (2*ε*q/5) • W := by
  let D := (2:ℂ) • (1:Mat) + (2*ε*q/5) • W
  have hd : D.trace = 8 := by norm_num [D, trace_one, ht]
  have hc (i : Label) :
      (5 * (D * S.P i).trace - D.trace) / 4 = (1 + ε * S.signHalf W q i) / 2 := by
    rw [hd]
    dsimp only [D, signHalf]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, trace_add, trace_smul,
      trace_smul, tr_P, smul_eq_mul, smul_eq_mul]
    ring
  unfold halfLabels
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (S.coordinates D)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc]
  split
  · rename_i h
    rw [h, ← sq, he, show ((1+1)/2 : ℂ) = 1 by norm_num, one_smul]
  · rename_i h
    have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp ((hs i).trans he.symm)).resolve_left h
    rw [neg, mul_neg, ← sq, he, add_neg_cancel, zero_div, zero_smul]

theorem involution_halves (comm : ∀ i, W * S.P i = S.P (σ i) * W)
    (hw : W * W = 1) (free : ∀ i, σ i ≠ i) (q : ℂ) (hq : q^2=5) :
    (∀ i, S.signHalf W q i = 1 ∨ S.signHalf W q i = -1) ∧
    (∀ i, S.signHalf W q (σ i) = S.signHalf W q i) ∧
    ∀ ε : ℂ, ε^2=1 → (S.halfLabels W q ε).card = 8 ∧
      (∑ i ∈ S.halfLabels W q ε, S.P i) = (2:ℂ) • (1:Mat) + (2*ε*q/5) • W := by
  have tr := S.involution_trace_zero comm hw free
  have hs (i : Label) : S.signHalf W q i ^ 2 = 1 := by
    rw [signHalf, mul_pow, hq, S.entry_square comm
      (c := 1) (by rw [one_smul, hw]), if_neg (free i)]
    norm_num
  refine ⟨fun i => sq_eq_sq_iff_eq_or_eq_neg.mp ((hs i).trans (one_pow 2).symm), ?_, ?_⟩
  · intro i
    rw [signHalf, signHalf, trace_mul_comm W (S.P (σ i)), ← comm]
  · intro ε he
    have h := S.half_sum tr q ε he hs
    refine ⟨?_, h⟩
    have hc := congrArg Matrix.trace h
    norm_num [trace_sum, trace_one, tr] at hc
    exact_mod_cast hc

/-- Idempotent onto the ε-eigenspace, where ε is either sign. -/
def eigHalf (W : Mat) (ε : ℂ) : Mat := (1/2 : ℂ) • ((1 : Mat) + ε • W)

theorem involution_eigHalf (comm : ∀ i, W * S.P i = S.P (σ i) * W)
    (hw : W * W = 1) (free : ∀ i, σ i ≠ i) (ε : ℂ) (he : ε^2 = 1) :
    (eigHalf W ε).trace = 2 ∧ W * eigHalf W ε = ε • eigHalf W ε ∧
      eigHalf W ε * eigHalf W ε = eigHalf W ε := by
  have h : W * eigHalf W ε = ε • eigHalf W ε := by
    unfold eigHalf
    rw [mul_smul_comm, mul_add, mul_one, mul_smul_comm, hw,
      smul_comm ε, smul_add ε, smul_smul ε, ← sq, he, one_smul, add_comm W]
  refine ⟨?_, h, ?_⟩
  · norm_num [eigHalf, trace_one, S.involution_trace_zero comm hw free]
  · conv => lhs; lhs; unfold eigHalf
    rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, h, smul_smul ε,
      ← sq, he, one_smul, ← two_smul ℂ, smul_smul]
    norm_num

end Sic4.SIC
