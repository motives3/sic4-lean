import Sic4.DyadicDeviation

/-! Polarization and translation of the second elementary sum. -/
namespace Sic4.Dyadic
open Finset

variable {R F ι : Type} [CommRing R] [Field F] [LinearOrder ι]

theorem pairs_map (φ : R →+* F) (s : Finset ι) (a : ι → R) :
    φ (pairs s a) = pairs s (fun i => φ (a i)) := by
  simp only [pairs, map_sum, map_mul]

theorem pairs_congr (φ : R →+* F) (s : Finset ι) (a c : ι → R)
    (h : ∀ i ∈ s, φ (a i) = φ (c i)) : φ (pairs s a) = φ (pairs s c) := by
  rw [pairs_map, pairs_map]
  unfold pairs
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact congrArg₂ (· * ·) (h i hi) (h j (mem_filter.mp hj).1)

variable [CharP F 2]

/-- In characteristic two the polar form is the dot product plus the
product of the two coordinate sums. -/
theorem pairs_add (s : Finset ι) (a b : ι → F) :
    pairs s (fun i => a i + b i) = pairs s a + pairs s b +
      (∑ i ∈ s, a i) * (∑ i ∈ s, b i) + (∑ i ∈ s, a i * b i) := by
  have mixed : (∑ i ∈ s, ∑ j ∈ s with i < j, (a i * b j + b i * a j)) =
      (∑ i ∈ s, a i) * (∑ i ∈ s, b i) + (∑ i ∈ s, a i * b i) := by
    have swap : (∑ i ∈ s, ∑ j ∈ s with i < j, b i * a j) =
        ∑ i ∈ s, ∑ j ∈ s, if j < i then a i * b j else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_comm (b j)]
    simp only [sum_add_distrib]
    rw [swap, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have diag : a i * b i = ∑ j ∈ s, if i = j then a i * b j else 0 := by
      simp [hi]
    rw [mul_sum, diag, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp [h, CharTwo.add_self_eq_zero]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  rw [add_assoc (pairs s a + pairs s b), ← mixed]
  unfold pairs
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Translating all eight coordinates preserves the second elementary sum
on the hyperplane of zero coordinate sum. -/
theorem pairs_shift (s : Finset ι) (a : ι → F) (c : F) (card : s.card = 8)
    (sum : (∑ i ∈ s, a i) = 0) : pairs s (fun i => a i + c) = pairs s a := by
  have count : pairs s (fun _ => (1 : ℤ)) = 28 := by
    have h := sum_square_pairs s (fun _ => (1 : ℤ))
    simp [card] at h
    omega
  have const : pairs s (fun _ => c) = 0 := by
    calc
      _ = Int.castRingHom F (pairs s (fun _ => (1 : ℤ))) * (c * c) := by
        rw [pairs_map]
        simp only [pairs, sum_mul, map_one, one_mul]
      _ = 0 := by
        rw [count, show (28 : ℤ) = 2 * 14 by decide, map_mul, map_ofNat,
          show (2 : F) = 0 from CharTwo.two_eq_zero, zero_mul, zero_mul]
  rw [pairs_add s a (fun _ => c), const, ← sum_mul, sum, zero_mul, zero_mul,
    add_zero, add_zero, add_zero]

end Sic4.Dyadic
