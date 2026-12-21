import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Recovering the dyadic moment equations from two lists of unit deviations. -/
namespace Sic4.Dyadic
open Finset

variable {R K : Type} [CommRing R] [Field K]

/-- Pull the two edge moments back to the coefficient ring after
partitioning the labels by residue and normalizing the second part by u. -/
theorem partition_moments (f : R →+* K) (inj : Function.Injective f)
    (s t : Finset (Fin 16)) (dis : Disjoint s t) (all : s ∪ t = univ)
    (u : R) (a b : Fin 16 → R) (y : Fin 16 → K)
    (hs : ∀ x ∈ s, f (1 + 2 * a x) = y x)
    (ht : ∀ x ∈ t, f (u * (1 + 2 * b x)) = y x)
    (mom : (∑ x, y x) = 20 ∧ (∑ x, (y x) ^ 2) = 40) :
    (s.card : R) + 2 * (∑ x ∈ s, a x) + u * ((t.card : R) + 2 * (∑ x ∈ t, b x)) = 20 ∧
    (s.card : R) + 4 * (∑ x ∈ s, a x) + 4 * (∑ x ∈ s, (a x) ^ 2) +
      u ^ 2 * ((t.card : R) + 4 * (∑ x ∈ t, b x) + 4 * (∑ x ∈ t, (b x) ^ 2)) = 40 := by
  have one (p : Finset (Fin 16)) (g : Fin 16 → R) :
      (p.card : R) + 2 * (∑ x ∈ p, g x) = ∑ x ∈ p, (1 + 2 * g x) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have square (p : Finset (Fin 16)) (g : Fin 16 → R) :
      (p.card : R) + 4 * (∑ x ∈ p, g x) + 4 * (∑ x ∈ p, (g x) ^ 2) =
      ∑ x ∈ p, (1 + 2 * g x) ^ 2 := by
    have expand (x : Fin 16) :
        (1 + 2 * g x) ^ 2 = 1 + 4 * g x + 4 * (g x) ^ 2 := by ring
    simp_rw [expand]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      nsmul_eq_mul, mul_one]
  constructor
  · apply inj
    rw [one s a, one t b, mul_sum, map_add, map_sum, map_sum, map_ofNat]
    have left : (∑ x ∈ s, f (1 + 2 * a x)) = ∑ x ∈ s, y x :=
      sum_congr rfl hs
    have right : (∑ x ∈ t, f (u * (1 + 2 * b x))) = ∑ x ∈ t, y x :=
      sum_congr rfl ht
    rw [left, right, ← sum_union dis, all, mom.1]
  · apply inj
    rw [square s a, square t b, mul_sum, map_add, map_sum, map_sum, map_ofNat]
    have left : (∑ x ∈ s, f ((1 + 2 * a x) ^ 2)) = ∑ x ∈ s, (y x) ^ 2 := by
      exact sum_congr rfl fun x hx => by rw [map_pow, hs x hx]
    have right : (∑ x ∈ t, f (u ^ 2 * (1 + 2 * b x) ^ 2)) = ∑ x ∈ t, (y x) ^ 2 := by
      exact sum_congr rfl fun x hx => by rw [← mul_pow, map_pow, ht x hx]
    rw [left, right, ← sum_union dis, all, mom.2]

/-- Opposite unit lists with product one modulo four have first
deviation sums whose sum is even. -/
theorem even_join {ι : Type} (s : Finset ι) (a c r : ι → R)
    [IsDomain R] [NeZero (2 : R)]
    (pair : ∀ i ∈ s, (1 + 2 * a i) * (1 + 2 * c i) = 1 + 4 * r i) :
    ∃ h : R, (∑ i ∈ s, a i) + (∑ i ∈ s, c i) = 2 * h := by
  refine ⟨∑ i ∈ s, (r i - a i * c i), ?_⟩
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  apply mul_left_cancel₀ (NeZero.ne (2 : R))
  linear_combination pair i hi

end Sic4.Dyadic
