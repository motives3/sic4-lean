import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two principal blocks and the prime-order permutation obstructions. -/

namespace Sic4.ThreeSpace

variable {K : Type*} [Field K]

/-- A symmetric perturbation with a common factor and zero diagonal
vanishes on each of the two indicated principal blocks. -/
theorem principal_blocks {I : Type*} {f h : I → K}
    (htwo : (2 : K) ≠ 0) (hd : ∀ i, f i * h i + h i * f i = 0)
    (i j : I) (same : f i = 0 ↔ f j = 0) :
    f i * h j + h i * f j = 0 := by
  have vanish (r : I) (hr : f r ≠ 0) : h r = 0 := by
    apply (mul_eq_zero.mp (show (2 * f r) * h r = 0 by
      linear_combination hd r)).resolve_left
    exact mul_ne_zero htwo hr
  by_cases hi : f i = 0
  · rw [hi, same.mp hi, zero_mul, mul_zero, add_zero]
  · rw [vanish i hi, vanish j (fun hj => hi (same.mpr hj)), zero_mul, mul_zero, add_zero]

/-- If the radical vector is fixed and the perturbation changes sign,
the other factor is odd under the permutation. -/
theorem odd_factor {I : Type*} {f h : I → K} {s : I → I}
    (htwo : (2 : K) ≠ 0) (r : I) (hr : f r ≠ 0)
    (hs : ∀ i, f (s i) = f i)
    (hn : ∀ i j, f (s i) * h (s j) + h (s i) * f (s j) =
      -(f i * h j + h i * f j)) (i : I) : h (s i) = -h i := by
  have q := hn r r
  rw [hs r] at q
  have t : h (s r) + h r = 0 := by
    apply (mul_eq_zero.mp (show (2 * f r) * (h (s r) + h r) = 0 by
      linear_combination q)).resolve_left
    exact mul_ne_zero htwo hr
  have p := hn r i
  rw [hs r, hs i] at p
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show f r * (h (s i) + h i) = 0 by
    linear_combination p - f i * t)).resolve_left
  exact hr

/-- Two distinct weights separate the two products. Applied to a radical
vector paired with itself, or to an odd vector paired with the change. -/
theorem two_weights {z w a b x y : K} (hw : z ≠ w)
    (h : a * x + b * y = 0) (k : z * a * x + w * b * y = 0) :
    a * x = 0 ∧ b * y = 0 := by
  have ha : a * x = 0 := by
    apply (mul_eq_zero.mp (show (z - w) * (a * x) = 0 by
      linear_combination k - w * h)).resolve_left
    exact sub_ne_zero.mpr hw
  exact ⟨ha, by linear_combination h - ha⟩

/-- No common nonzero annihilator for the two odd coordinates.
The support hypotheses mean that the first vector cannot be carried
by a single level. -/
theorem odd_obstruction {z w a b x y : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : z ≠ w)
    (h : a * x + b * y = 0) (k : z * a * x + w * b * y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨p,q⟩ := two_weights hw h k
  exact ⟨(mul_eq_zero.mp p).resolve_left ha, (mul_eq_zero.mp q).resolve_left hb⟩

/-- A singular three by three circulant has zero row sum in characteristic three. -/
theorem cyclic_sum {a b c : K} (h3 : (3 : K) = 0)
    (h : a * (a*a - b*c) - b * (c*a - b*b) + c * (c*c - a*b) = 0) :
    a + b + c = 0 := by
  by_contra ht
  apply pow_ne_zero 3 ht
  linear_combination h + (a^2*b + a*b^2 + a^2*c + a*c^2 + b^2*c + b*c^2 +
    3*a*b*c) * h3

/-- The diagonal entry of the compression in a swapped difference is nonzero. -/
theorem swap_norm {g l : K} (hl : l ≠ 0) (htwo : (2 : K) ≠ 0)
    (hg : g * g = -1) : -2 * l * (2 - 2 * g) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htwo) hl)
  intro h
  have t : 1 - g = 0 := (mul_eq_zero.mp (show 2 * (1 - g) = 0 by
    linear_combination h)).resolve_left htwo
  apply htwo
  linear_combination hg + (1 + g) * t

/-- Pivot factorization of a symmetric hollow matrix of rank two.
The two parts are the zero set of one pivot coordinate and its complement. -/
theorem hollow_cut {I : Type*} {D : I → I → K} {u v : I → K} {p : K}
    (htwo : (2 : K) ≠ 0) (hp : p ≠ 0)
    (diag : ∀ i, D i i = 0)
    (pivot : ∀ i j, p * D i j = u i * v j + v i * u j)
    (i j : I) (same : u i = 0 ↔ u j = 0) : D i j = 0 := by
  have hd (r : I) : u r * v r + v r * u r = 0 := by
    rw [← pivot, diag, mul_zero]
  have h := principal_blocks htwo hd i j same
  exact (mul_eq_zero.mp ((pivot i j).trans h)).resolve_left hp

/-- If neither root is rational the Frobenius image must be the other
root, given equality of both elementary symmetric functions. -/
theorem exchange_root {a b c d : K} (hs : a+b = c+d) (hp : a*b = c*d)
    (hne : a ≠ c) : a = d := by
  have h : (a-c)*(a-d) = 0 := by
    linear_combination a*hs - hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

end Sic4.ThreeSpace
