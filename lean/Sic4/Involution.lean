import Sic4.Character
import Sic4.Count
import Mathlib.Tactic.Choose

/-! A nontrivial projective involution has no fixed SIC line.
The proof uses projector identities and rational arithmetic, without spectral
multiplicity assumptions or a classification of SICs. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {U : Mat} {σ : Equiv.Perm Label}

theorem scalar_on_fixed (comm : ∀ i, U * S.P i = S.P (σ i) * U)
    {i : Label} (hi : σ i = i) :
    U * S.P i = (U * S.P i).trace • S.P i := by
  have hc := comm i
  rw [hi] at hc
  rw [trace_mul_comm, ← sandwich, ← hc, Matrix.mul_assoc, P_idem]

theorem same_fixed_value (comm : ∀ i, U * S.P i = S.P (σ i) * U)
    {i j : Label} (hi : σ i = i) (hj : σ j = j) :
    (U * S.P i).trace = (U * S.P j).trace := by
  have hc := comm i
  rw [hi] at hc
  have hn : (S.P i * S.P j).trace ≠ 0 := by
    rw [tr_pair]
    split <;> norm_num
  apply mul_right_cancel₀ hn
  calc
    _ = ((U * S.P i) * S.P j).trace := by
        conv => rhs; rw [S.scalar_on_fixed comm hi, smul_mul_assoc, trace_smul, smul_eq_mul]
    _ = _ := by
        conv => lhs; rw [hc, Matrix.mul_assoc, S.scalar_on_fixed comm hj, mul_smul_comm,
          trace_smul, smul_eq_mul]

theorem entry_square (comm : ∀ i, U * S.P i = S.P (σ i) * U)
    {c : ℂ} (sqU : U * U = c • (1 : Mat)) (i : Label) :
    (U * S.P i).trace ^ 2 = c * (if σ i = i then 1 else 1 / 5) := by
  rw [sq, S.product_entry, comm i, Matrix.mul_assoc (S.P (σ i)) U U,
    sqU, mul_smul_comm, mul_one, smul_mul_assoc, trace_smul, smul_eq_mul, tr_pair]

private theorem normalized_free
    (comm : ∀ i, U * S.P i = S.P (σ i) * U) (sqU : U * U = 1)
    {a b : Label} (ha : σ a = a) (hb : σ b ≠ b)
    (norm : (U * S.P a).trace = 1) : False := by
  have act (i : Label) : U * S.P i * U = S.P (σ i) := by
    rw [comm, Matrix.mul_assoc, sqU, mul_one]
  have entry (i : Label) : (U * S.P i).trace ^ 2 =
      if σ i = i then 1 else 1 / 5 := by
    simpa only [one_mul] using S.entry_square comm
      (c := 1) (by rw [one_smul, sqU]) i
  let z := 5 * (U * S.P b).trace
  have hz : z ^ 2 = 5 := by
    dsimp [z]
    rw [mul_pow, entry, if_neg hb]
    norm_num
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have values (i : Label) : ∃ k : ℤ, (U * S.P i).trace =
      (if σ i = i then (1 : ℂ) else 0) + k / z := by
    by_cases hi : σ i = i
    · refine ⟨0, ?_⟩
      rw [if_pos hi, Int.cast_zero, zero_div, add_zero, S.same_fixed_value comm hi ha, norm]
    have h : ((U * S.P i).trace * z) ^ 2 = (1 : ℂ) ^ 2 := by
      rw [mul_pow, hz, entry, if_neg hi]
      norm_num
    simp only [if_neg hi, zero_add]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h) with hp | hm
    · exact ⟨1, (eq_div_iff hz0).mpr (by simpa using hp)⟩
    · exact ⟨-1, (eq_div_iff hz0).mpr (by simpa using hm)⟩
  choose k hk using values
  have total := S.sum_tr U
  simp_rw [hk] at total
  rw [Finset.sum_add_distrib, fixed_sum, ← Finset.sum_div, ← Int.cast_sum] at total
  have eqn : (((fixed σ).card : ℂ) + (↑(∑ i, k i) : ℂ) / z)^2 =
      16 * (fixed σ).card := by
    rw [total, S.fixed_trace U U σ sqU act]
    ring
  rcases count_dichotomy _ _ z hz eqn with h0 | h16
  · have hm : a ∈ fixed σ := by simp [fixed, ha]
    rw [Finset.card_eq_zero.mp h0] at hm
    exact Finset.notMem_empty a hm
  · have hall : fixed σ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [Label, h16]
    have hm : b ∈ fixed σ := by rw [hall]; exact Finset.mem_univ b
    exact hb (Finset.mem_filter.mp hm).2

/-- A nonzero scalar square is enough. We do not assume a normalized lift,
a Hermitian representative, or a particular permutation cycle structure. -/
theorem projective_involution_free
    (comm : ∀ i, U * S.P i = S.P (σ i) * U)
    {c : ℂ} (hc : c ≠ 0) (sqU : U * U = c • (1 : Mat))
    (moves : ∃ b, σ b ≠ b) : ∀ a, σ a ≠ a := by
  intro a ha
  obtain ⟨b, hb⟩ := moves
  let t := (U * S.P a).trace
  have ht : t ^ 2 = c := by
    rw [show t = (U * S.P a).trace from rfl, S.entry_square comm sqU, if_pos ha, mul_one]
  have ht0 : t ≠ 0 := by
    intro h
    apply hc
    rw [← ht, h, zero_pow (by decide : 2 ≠ 0)]
  apply S.normalized_free (U := t⁻¹ • U) _ _ ha hb
  · rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ ht0
  · intro i
    rw [smul_mul_assoc, mul_smul_comm, comm]
  · rw [smul_mul_assoc, mul_smul_comm, sqU, smul_smul, smul_smul,
      ← sq, inv_pow, ht, inv_mul_cancel₀ hc, one_smul]


/-- The projective action on labels is faithful. -/
theorem scalar_of_fixes_all
    (comm : ∀ i, U * S.P i = S.P (σ i) * U) (allfix : ∀ i, σ i = i) :
    ∃ t : ℂ, U = t • (1 : Mat) := by
  let d := (5 * (U * S.P 0).trace - U.trace) / 4
  refine ⟨d * 4, ?_⟩
  calc
    U = ∑ i, d • S.P i := by
      refine (S.coordinates U).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.same_fixed_value comm (allfix i) (allfix 0)]
    _ = _ := by rw [← Finset.smul_sum, S.tight, smul_smul]

/-- Every nonscalar unitary that permutes the projectors and has scalar
square fixes no label. This version uses the original, unscaled lift. -/
theorem unitary_involution_free
    (hu : Uᴴ * U = 1) (act : ∀ i, U * S.P i * Uᴴ = S.P (σ i))
    {c : ℂ} (sqU : U * U = c • (1 : Mat))
    (nontrivial : ∀ t : ℂ, U ≠ t • (1 : Mat)) : ∀ i, σ i ≠ i := by
  have comm (i : Label) : U * S.P i = S.P (σ i) * U := by
    rw [← act i, Matrix.mul_assoc (U * S.P i), hu, mul_one]
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at sqU
    have e : Uᴴ * (U * U) = 0 := by rw [sqU, mul_zero]
    rw [← Matrix.mul_assoc, hu, one_mul] at e
    exact nontrivial 0 (by rw [e, zero_smul])
  apply S.projective_involution_free comm hc sqU
  by_contra hn
  have he (i : Label) : σ i = i := by
    by_contra h
    exact hn ⟨i, h⟩
  obtain ⟨t, ht⟩ := S.scalar_of_fixes_all comm he
  exact nontrivial t ht

end Sic4.SIC
