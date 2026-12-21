import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Pair sums and first deviations of reciprocal entries at a dyadic place. -/
namespace Sic4.Dyadic
open Finset

/-- The second elementary sum, counting each unordered pair exactly once. -/
def pairs {R ι : Type} [CommRing R] [LinearOrder ι] (s : Finset ι) (a : ι → R) : R :=
  ∑ i ∈ s, ∑ j ∈ s with i < j, a i * a j

theorem sum_square_pairs {R ι : Type} [CommRing R] [LinearOrder ι]
    (s : Finset ι) (a : ι → R) :
    (∑ i ∈ s, a i)^2 = (∑ i ∈ s, (a i)^2) + 2 * pairs s a := by
  have split : 2 * pairs s a =
      (∑ i ∈ s, ∑ j ∈ s, if i < j then a i * a j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, if j < i then a i * a j else 0) := by
    simp only [two_mul, pairs, sum_filter]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm (a j)]
  rw [pow_two, sum_mul, split, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have diag : (a i)^2 = ∑ j ∈ s, if i = j then a i * a j else 0 := by
    simp [hi, pow_two]
  rw [mul_sum, diag, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

theorem sum_sq_mod {R F ι : Type} [CommRing R] [Field F] [CharP F 2]
    (φ : R →+* F) (s : Finset ι) (a : ι → R) :
    φ (∑ i ∈ s, (a i)^2) = (φ (∑ i ∈ s, a i))^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, sum_insert hi, map_add, map_add, map_pow, ih, add_sq,
      show (2 : F) = 0 from CharTwo.two_eq_zero, zero_mul, zero_mul, add_zero]

/-- The two sums of first deviations have the same residue after a further
division by two whenever their product corrections sum to zero on reduction. -/
theorem reverse_deviation {R F ι : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    [Field F] [CharP F 2] (φ : R →+* F) (s : Finset ι) (a c r : ι → R)
    (pair : ∀ i ∈ s, (1 + 2 * a i) * (1 + 2 * c i) = 1 + 4 * r i) :
    (∀ i ∈ s, φ (a i) = φ (c i)) ∧ ∀ x y : R,
      (∑ i ∈ s, a i) = 2 * x → (∑ i ∈ s, c i) = 2 * y →
      φ (∑ i ∈ s, r i) = 0 → φ x = φ y := by
  have half (i : ι) (hi : i ∈ s) :
      a i + c i + 2 * (a i * c i) = 2 * r i := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination pair i hi
  have same (i : ι) (hi : i ∈ s) : φ (a i) = φ (c i) := by
    have e : φ (a i) + φ (c i) = 0 := by
      simpa [map_ofNat, CharTwo.two_eq_zero] using congrArg φ (half i hi)
    rwa [← CharTwo.sub_eq_add, sub_eq_zero] at e
  refine ⟨same, ?_⟩
  intro x y hx hy hr
  have e : (∑ i ∈ s, (a i + c i + 2 * (a i * c i))) = ∑ i ∈ s, 2 * r i :=
    sum_congr rfl half
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy] at e
  have total : x + y + (∑ i ∈ s, a i * c i) = ∑ i ∈ s, r i := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination e
  have prod : φ (∑ i ∈ s, a i * c i) = 0 := by
    calc
      _ = φ (∑ i ∈ s, (a i)^2) := by
        rw [map_sum, map_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [map_mul, map_pow, same i hi, pow_two]
      _ = 0 := by
        rw [sum_sq_mod, hx]
        simp [map_ofNat, CharTwo.two_eq_zero]
  have result := congrArg φ total
  rwa [map_add, map_add, prod, add_zero, hr, ← CharTwo.sub_eq_add, sub_eq_zero] at result

end Sic4.Dyadic
