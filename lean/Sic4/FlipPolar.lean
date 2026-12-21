import Sic4.SignComparison
import Sic4.PoleReduction

/-! Polarizing a changed column against a common one produces a vector
supported on precisely the changed entries of the column. -/

namespace Sic4.SIC
open Finset

private theorem polar_column (M : Matrix Label Label ℂ) (rt : M.rank ≤ 4)
    (diag : ∀ i, M i i = 1) (pair : ∀ i j, i ≠ j → M i j * M j i = 1/5)
    (a x i : Label) :
    ∑ j, 5 * M i j ^ 2 * (5 * M j a * M j x) = 8 * (5 * M i a * M i x) := by
  obtain ⟨R,e⟩ := Reciprocal.of_gram_rank_le M rt diag pair (by norm_num)
  have pol := PoleReduction.polarized_gram R i a i x
  have entry (j k) : R.gram j k = M j k := congrFun (congrFun e j) k
  simp only [entry] at pol
  calc
    _ = 5 * (5 * (∑ j, (M i j * M j a) * (M i j * M j x))) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [pol]; ring

variable (S : SIC)

/-- Restriction to the changes preserves the polarized equation on
all rows, including those outside the set of changes. -/
theorem polar_cut (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (a : Label) (col : ∀ i, S.signGram i a = T i a) (x : Label) :
    let B := univ.filter fun i => S.signGram i x ≠ T i x
    let f := fun i => 5 * S.signGram i a * S.signGram i x
    ∀ i, (∑ j ∈ B, 5 * S.signGram i j ^ 2 * f j) = if i ∈ B then 8 * f i else 0 := by
  intro B f
  have sq (i j) : T i j ^ 2 = S.signGram i j ^ 2 := by
    rcases sg i j with e | e <;> simp [e]
  have sign (i : Label) (hi : i ∈ B) : T i x = -S.signGram i x :=
    (sg i x).resolve_left (fun e => (mem_filter.mp hi).2 e.symm)
  intro i
  have eq (j : Label) :
      5 * S.signGram i j ^ 2 * (5 * S.signGram j a * S.signGram j x) -
      5 * T i j ^ 2 * (5 * T j a * T j x) =
      if S.signGram j x ≠ T j x then 2 * (5 * S.signGram i j ^ 2 * f j) else 0 := by
    rw [sq, ← col]
    unfold f
    split
    · rename_i h
      rw [sign j (mem_filter.mpr ⟨mem_univ _,h⟩)]
      ring
    · rename_i h
      rw [not_ne_iff.mp h, sub_self]
  have sum := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  rw [sum_sub_distrib, polar_column S.signGram S.signGram_rank S.unit S.signGram_pair,
    polar_column T rt diag pair, ← col i, ← sum_filter, ← mul_sum] at sum
  change _ = 2 * ∑ j ∈ B, 5 * S.signGram i j ^ 2 * f j at sum
  split
  · next hi =>
      rw [sign i hi] at sum
      unfold f at sum ⊢
      linear_combination -sum / 2
  · next hi =>
      have e : S.signGram i x = T i x := by simpa [B] using hi
      rw [← e, sub_self] at sum
      exact (mul_eq_zero.mp sum.symm).resolve_left (by norm_num)

/-- On a flip neighborhood the squared off-diagonal phases have a flat
eigenvector of eigenvalue three for each common column. -/
theorem flip_polar (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (a : Label) (col : ∀ i, S.signGram i a = T i a) (x : Label) :
    let B := univ.filter fun i => S.signGram i x ≠ T i x
    let f := fun i => 5 * S.signGram i a * S.signGram i x
    (∀ i ∈ B, Complex.normSq (f i) = 1) ∧
      (∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i) := by
  intro B f
  constructor
  · intro i hi
    have ne := (mem_filter.mp hi).2
    have ix : i ≠ x := by rintro rfl; exact ne ((S.unit i).trans (diag i).symm)
    have ia : i ≠ a := by
      rintro rfl
      apply ne
      apply mul_right_cancel₀ (show S.signGram x i ≠ 0 from S.overlap_nonzero x i)
      rw [S.signGram_pair i x ix, col x, pair i x ix]
    change Complex.normSq (5 * overlap (S.v i) (S.v a) * overlap (S.v i) (S.v x)) = 1
    rw [map_mul, map_mul, S.angle i a ia, S.angle i x ix]
    norm_num
  · intro i hi
    have e := S.polar_cut T rt diag pair sg a col x i
    change (∑ j ∈ B, 5 * S.signGram i j ^ 2 * f j) = if i ∈ B then 8 * f i else 0 at e
    rw [if_pos hi, ← add_sum_erase _ _ hi, show S.signGram i i = 1 from S.unit i] at e
    linear_combination e

end Sic4.SIC
