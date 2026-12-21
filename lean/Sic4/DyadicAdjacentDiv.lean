import Sic4.DyadicAdjacent
import Sic4.DyadicLift

/-! Divisibility of mixed edge sums at a triangle of unit weight. -/

namespace Sic4.Dyadic

open Finset

/-- At a triangle whose edge value lifts to a unit, the mixed sum of
two integral edge combinations is divisible by four. The square sum
of the product of consecutive edges is divisible by eight. -/
theorem adjacent_div {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K] [CharZero K]
    (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (e : R) (ne : φ e ≠ 0) (he : f e = edge T q i j k) :
    (∀ (A B : Fin 16 → R) (p r h g : R),
      (∀ x, f (A x) = f p * edge T q i j x + f r * edge T q j i x) →
      (∀ x, f (B x) = f h * edge T q j k x + f g * edge T q k j x) →
      (4 : R) ∣ ∑ x, A x * B x) ∧
    (∀ y : Fin 16 → R, (∀ x, f (y x) = edge T q i j x * edge T q j k x) →
      (8 : R) ∣ ∑ x, (y x) ^ 2) := by
  have forward : f e = edge T q k i j := by
    rw [he]
    unfold edge
    ring
  have pair : f e * edge T q i k j = 5 := by
    rw [forward]
    unfold edge
    linear_combination
      q ^ 2 * T j k * T k j * T i k * T k i * opp i j ij +
      q ^ 2 * T i k * T k i * opp j k jk + q ^ 2 * opp i k ik + sq
  constructor
  · intro A B p r h g ha hb
    obtain ⟨d, hd⟩ := (units e ne).exists_right_inv
    have backward : f (5 * d) = edge T q i k j := by
      rw [map_mul, map_ofNat, ← pair, mul_right_comm, ← map_mul, hd, map_one, one_mul]
    obtain ⟨first, head, tail⟩ := adjacent_moments T q sq rank diag opp i j k ij jk ik
    have last := (adjacent_moments T q sq rank diag opp k j i jk.symm ij.symm ik.symm).1
    have expand (x : Fin 16) : f (A x * B x) =
        f (p * h) * (edge T q i j x * edge T q j k x) +
        f (p * g) * (edge T q i j x * edge T q k j x) +
        f (r * h) * (edge T q j i x * edge T q j k x) +
        f (r * g) * (edge T q k j x * edge T q j i x) := by
      simp only [map_mul, ha, hb]
      ring
    refine ⟨p * h * (5 + 5 * e) + p * g * 10 + r * h * 10 + r * g * (5 + 5 * (5 * d)),
      inj ?_⟩
    rw [map_sum]
    simp_rw [expand, sum_add_distrib, ← Finset.mul_sum]
    rw [first, head, tail, last, ← forward, ← backward]
    simp only [map_add, map_mul, map_ofNat]
    ring
  · intro y hy
    have term (x : Fin 16) : f ((y x) ^ 2) =
        (f e) ^ 2 * (edge T q i k x) ^ 2 + (if x = j then 600 else 0) := by
      rw [map_pow, hy, edge_chain_corrected T q sq diag opp i j k ij jk ik,
        ← forward, ← mul_pow]
      by_cases h : x = j
      · subst x
        rw [if_pos rfl, if_pos rfl, pair]
        norm_num
      rw [if_neg h, if_neg h, add_zero, add_zero]
    have square : (∑ x, edge T q i k x ^ 2) = 40 :=
      (edge_moments T q sq rank diag opp i k ik).2
    refine ⟨5 * e ^ 2 + 75, inj ?_⟩
    rw [map_sum]
    simp_rw [term]
    rw [sum_add_distrib, ← Finset.mul_sum, square, sum_ite_eq', if_pos (mem_univ _)]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring

end Sic4.Dyadic
