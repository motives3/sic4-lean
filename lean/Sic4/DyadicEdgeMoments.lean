import Sic4.PoleReduction

/-! The two edge moments, including both endpoints of the edge. -/

namespace Sic4.Dyadic

open Matrix

/-- A reciprocal matrix of rank at most four with diagonal √5 has
first and second edge sums 20 and 40 after multiplying the oriented
triple products by √5. -/
theorem edge_moments {K : Type} [Field K] [CharZero K]
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1) (i j : Fin 16) (ij : i ≠ j) :
    (∑ x, q * T i x * T x j * T j i) = 20 ∧
    (∑ x, (q * T i x * T x j * T j i) ^ 2) = 40 := by
  have nq : q ≠ 0 := by
    intro h
    rw [h] at sq
    norm_num at sq
  have hr : (q⁻¹ • T).rank ≤ 4 := by
    have le := Matrix.rank_mul_le_right (q⁻¹ • (1 : Matrix Label Label K)) T
    rw [Matrix.smul_mul, one_mul] at le
    exact le.trans rank
  have hu (x : Label) : (q⁻¹ • T) x x = 1 := by
    rw [Matrix.smul_apply, smul_eq_mul, diag, inv_mul_cancel₀ nq]
  have ha (x y : Label) (ne : x ≠ y) :
      (q⁻¹ • T) x y * (q⁻¹ • T) y x = 1 / 5 := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, opp x y ne, mul_one, ← pow_two, inv_pow, sq, one_div]
  obtain ⟨R, hR⟩ := Reciprocal.of_gram_rank_le _ hr hu ha (by norm_num)
  have gram (x y : Label) : T x y = q * R.gram x y := by
    change T x y = q * R.gramMatrix x y
    rw [hR, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ nq]
  have pair : R.gram i j * R.gram j i = 1 / 5 := R.angle i j ij
  have term (x : Label) : q * T i x * T x j * T j i =
      (25 * R.gram j i) * (R.gram i x * R.gram x j) := by
    rw [gram, gram, gram]
    linear_combination (q ^ 2 + 5) * R.gram j i * R.gram i x * R.gram x j * sq
  simp_rw [term]
  constructor
  · rw [← Finset.mul_sum, R.gram_square (by norm_num)]
    linear_combination 100 * pair
  · simp_rw [mul_pow (25 * R.gram j i), pow_two]
    rw [← Finset.mul_sum]
    have h := PoleReduction.polarized_gram R i j i j
    linear_combination
      125 * (R.gram j i) ^ 2 * h +
      1000 * (R.gram i j * R.gram j i + (1 : K) / 5) * pair

end Sic4.Dyadic
