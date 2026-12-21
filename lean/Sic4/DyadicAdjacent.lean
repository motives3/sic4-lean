import Sic4.DyadicEdgeMoments

/-! Products of edges meeting at a common label. -/

namespace Sic4.Dyadic

open Matrix

variable {K : Type} [Field K]

/-- The oriented edge list, with its two endpoints included. -/
def edge (T : Matrix (Fin 16) (Fin 16) K) (q : K) (i j x : Fin 16) : K :=
  q * T i x * T x j * T j i

/-- Along a consecutive pair the edge product follows the closing
edge, except at the middle label, where the correction is 25 − 5. -/
theorem edge_chain_corrected [CharZero K] (T : Matrix (Fin 16) (Fin 16) K) (q : K)
    (sq : q ^ 2 = 5) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (x : Fin 16) :
    edge T q i j x * edge T q j k x =
      edge T q k i j * edge T q i k x + (if x = j then 20 else 0) := by
  by_cases xj : x = j
  · subst x
    have left : edge T q i j j = 5 := by
      unfold edge
      rw [diag]
      linear_combination q ^ 2 * opp i j ij + sq
    have right : edge T q j k j = 5 := by
      unfold edge
      rw [diag]
      linear_combination q ^ 2 * opp j k jk + sq
    have back : edge T q k i j * edge T q i k j = 5 := by
      unfold edge
      linear_combination
        q ^ 2 * T j k * T k j * T i k * T k i * opp i j ij +
        q ^ 2 * T i k * T k i * opp j k jk + q ^ 2 * opp i k ik + sq
    rw [left, right, back, if_pos rfl]
    norm_num
  rw [if_neg xj, add_zero]
  unfold edge
  linear_combination
    q ^ 2 * T i x * T j i * T x k * T k j * (opp x j xj - opp i k ik)

/-- At a label other than the common vertex, the two middle entries
cancel by reciprocity. -/
theorem edge_chain [CharZero K] (T : Matrix (Fin 16) (Fin 16) K) (q : K)
    (sq : q ^ 2 = 5) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (x : Fin 16) (xj : x ≠ j) :
    edge T q i j x * edge T q j k x = edge T q k i j * edge T q i k x := by
  rw [edge_chain_corrected T q sq diag opp i j k ij jk ik, if_neg xj, add_zero]

/-- The cross moment of consecutive edges depends on the closing
triangle. Both orientations with a common head or tail give forty. -/
theorem adjacent_moments [CharZero K] (T : Matrix (Fin 16) (Fin 16) K) (q : K)
    (sq : q ^ 2 = 5) (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (∑ x, edge T q i j x * edge T q j k x) = 4 * (5 + 5 * edge T q k i j) ∧
    (∑ x, edge T q i j x * edge T q k j x) = 4 * 10 ∧
    (∑ x, edge T q j i x * edge T q j k x) = 4 * 10 := by
  constructor
  · have total : (∑ x, edge T q i k x) = 20 :=
      (edge_moments T q sq rank diag opp i k ik).1
    simp_rw [edge_chain_corrected T q sq diag opp i j k ij jk ik]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, total, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
    ring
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
  have polar (r s t w : Label) :
      (∑ x, (T r x * T x s) * (T t x * T x w)) =
        4 * (T r w * T t s + T r s * T t w) := by
    have term (x : Label) : (T r x * T x s) * (T t x * T x w) =
        25 * ((R.gram r x * R.gram x s) * (R.gram t x * R.gram x w)) := by
      rw [gram, gram, gram, gram]
      linear_combination
        (q ^ 2 + 5) * R.gram r x * R.gram x s * R.gram t x * R.gram x w * sq
    simp_rw [term]
    rw [← Finset.mul_sum, gram, gram, gram, gram]
    linear_combination
      5 * PoleReduction.polarized_gram R r s t w -
      4 * (R.gram r w * R.gram t s + R.gram r s * R.gram t w) * sq
  have cross (r s t w : Label) :
      (∑ x, edge T q r s x * edge T q t w x) =
        20 * T s r * T w t * (T r w * T t s + T r s * T t w) := by
    have term (x : Label) : edge T q r s x * edge T q t w x =
        (q ^ 2 * T s r * T w t) * ((T r x * T x s) * (T t x * T x w)) := by
      unfold edge
      ring
    simp_rw [term]
    rw [← Finset.mul_sum, polar, sq]
    ring
  rw [cross, cross]
  constructor <;> linear_combination 40 * T j k * T k j * opp i j ij + 40 * opp j k jk

end Sic4.Dyadic
