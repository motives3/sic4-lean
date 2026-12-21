import Sic4.DyadicAdjacent

/-! Quadratic sum of the antisymmetric part of an edge list. -/

namespace Sic4.Dyadic

/-- The two endpoints contribute 25 each to the cross sum of an edge
and its reversal. Each of the other fourteen labels contributes five. -/
theorem skew_square {K : Type} [Field K] [CharZero K]
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (ij : i ≠ j) (h : K) :
    (∑ x, (h * (edge T q i j x - edge T q j i x)) *
      (h * (edge T q i j x - edge T q j i x))) = 16 * (-10 * h ^ 2) := by
  have pair (x : Fin 16) : edge T q i j x * edge T q j i x =
      5 + (if x = i then 20 else 0) + (if x = j then 20 else 0) := by
    calc
      _ = q ^ 2 * (T i j * T j i) * (T i x * T x i) * (T j x * T x j) := by
        unfold edge
        ring
      _ = _ := by
        rw [sq, opp i j ij]
        by_cases xi : x = i
        · subst x
          rw [diag, ← pow_two, sq, opp j i ij.symm, if_pos rfl, if_neg ij]
          norm_num
        by_cases xj : x = j
        · subst x
          rw [diag, ← pow_two, sq, opp i j ij, if_neg ij.symm, if_pos rfl]
          norm_num
        rw [opp i x (Ne.symm xi), opp j x (Ne.symm xj), if_neg xi, if_neg xj]
        norm_num
  have cross : (∑ x, edge T q i j x * edge T q j i x) = 120 := by
    simp_rw [pair]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
    norm_num
  have fwd : (∑ x, edge T q i j x ^ 2) = 40 :=
    (edge_moments T q sq rank diag opp i j ij).2
  have rev : (∑ x, edge T q j i x ^ 2) = 40 :=
    (edge_moments T q sq rank diag opp j i ij.symm).2
  have expand (u v : K) :
      h * (u - v) * (h * (u - v)) = h ^ 2 * (u ^ 2 + v ^ 2 - 2 * (u * v)) := by
    ring
  simp_rw [expand]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, fwd, rev, cross]
  ring

end Sic4.Dyadic
