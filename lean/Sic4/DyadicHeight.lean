import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local obstructions for unit blocks and pole triangles at two. -/
namespace Sic4.Dyadic

open Finset

section Ring
variable {R : Type} [CommRing R]

private theorem ratio_cube (x y : R) (h : x + y = 1) (k : x * y = 1) :
    x ^ 3 = -1 := by
  linear_combination x * (x + 1) * h - (x + 1) * k

/-- A rank-one matrix modulo four with diagonal one cannot have all
opposite off-diagonal entries adding up to one on a triple. -/
theorem incompatible_unit_ratios (h2 : (2 : R) ≠ 0)
    (x u y v z w : R)
    (hx : x + u = 1) (hy : y + v = 1) (hz : z + w = 1)
    (px : x * u = 1) (py : y * v = 1) (pz : z * w = 1)
    (mul : x * y = z) : False := by
  have hc := ratio_cube z w hz pz
  rw [← mul, mul_pow, ratio_cube x u hx px, ratio_cube y v hy py] at hc
  apply h2
  linear_combination hc

/-- In a field there are at most two admissible nonzero ratios to a
fixed coordinate. Thus the rank-one residue pattern has size at most three. -/
theorem three_ratios_repeat [IsDomain R]
    (x y z : R)
    (hx : x ^ 2 - x + 1 = 0) (hy : y ^ 2 - y + 1 = 0)
    (hz : z ^ 2 - z + 1 = 0) : x = y ∨ x = z ∨ y = z := by
  by_cases a : x = y
  · exact Or.inl a
  by_cases b : x = z
  · exact Or.inr (Or.inl b)
  have f : (x - y) * (x + y - 1) = 0 := by linear_combination hx - hy
  have g : (x - z) * (x + z - 1) = 0 := by linear_combination hx - hz
  have f' := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr a)
  have g' := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr b)
  right
  right
  linear_combination f' - g'

variable {ι : Type}

private theorem sum_square_aux (s : Finset ι) (a : ι → R) :
    ∃ b : R, (∑ i ∈ s, a i) ^ 2 = (∑ i ∈ s, (a i) ^ 2) + 2 * b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b + a i * (∑ j ∈ s, a j), ?_⟩
    rw [sum_insert hi, sum_insert hi]
    linear_combination hb

/-- For a positive pole of integral order at least two, scale the terms
on the maximal level to 1 + 2a. Terms off this level have been removed
when divisible by four. The surviving count vanishes modulo eight. -/
theorem constant_pole_digit [IsDomain R] [NeZero (2 : R)] (s : Finset ι) (a : ι → R)
    (hs : (4 : R) ∣ ∑ i ∈ s, (1 + 2 * a i))
    (ht : (8 : R) ∣ ∑ i ∈ s, (1 + 2 * a i) ^ 2) :
    (8 : R) ∣ (s.card : R) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := ht
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hA
  have ex (i : ι) : (1 + 2 * a i) ^ 2 = 1 + 4 * a i + 4 * (a i) ^ 2 := by ring
  simp only [ex, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hB
  let d := A - 2 * B + (∑ i ∈ s, a i) + (∑ i ∈ s, (a i) ^ 2)
  have hd : (∑ i ∈ s, a i) = 2 * d := by
    apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
    dsimp [d]
    linear_combination hA - hB
  obtain ⟨b,hb⟩ := sum_square_aux s a
  rw [hd] at hb hB
  refine ⟨B - d - 2 * d ^ 2 + b, ?_⟩
  linear_combination hB + 4 * hb

end Ring
end Sic4.Dyadic
