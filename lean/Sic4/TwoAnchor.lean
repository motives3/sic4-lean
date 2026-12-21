import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scalar and incidence steps for the reconstruction at two anchors. -/

namespace Sic4.TwoAnchor

variable {K : Type*} [Field K]

/-- Equal symmetric parts and equal opposite products give equal
squares of the skew parts. The offset is symmetric. -/
theorem skew_square {x y u v s : K} (h : x + y = u + v)
    (hp : (s + x) * (s + y) = (s + u) * (s + v)) :
    (x - y)^2 = (u - v)^2 := by
  linear_combination (x + y + u + v + 4 * s) * h - 4 * hp

/-- Two incidence coordinates that agree pairwise in at least one
slot must be constant in one common slot. -/
theorem one_slot {I A B : Type*} {p : I → A} {q : I → B}
    (h : ∀ i j, p i = p j ∨ q i = q j) :
    (∀ i j, p i = p j) ∨ ∀ i j, q i = q j := by
  classical
  by_cases hp : ∀ i j, p i = p j
  · exact Or.inl hp
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    obtain ⟨j, hij⟩ := not_forall.mp hi
    have qij := (h i j).resolve_left hij
    have hq : ∀ k, q k = q i := by
      intro k
      rcases h k i with hki | hki
      · exact ((h k j).resolve_left (fun hkj => hij (hki.symm.trans hkj))).trans qij.symm
      · exact hki
    exact Or.inr fun a b => (hq a).trans (hq b).symm

/-- An equal square after a change of graph planes leaves two
possibilities for the old skew entry, in product form. -/
theorem graph_product {a b C t u : K} (htwo : (2 : K) ≠ 0)
    (h : (b - a) * u = 2 * C + (a + b) * t) (h2 : u^2 = t^2) :
    (C + a * t) * (C + b * t) = 0 := by
  apply (mul_eq_zero.mp (show 2^2 * ((C + a * t) * (C + b * t)) = 0 by
    linear_combination (b - a)^2 * h2 - ((b - a) * u + 2 * C + (a + b) * t) * h)).resolve_left
  exact pow_ne_zero 2 htwo

/-- A common projective scale for all pairs of squared determinants.
This version keeps the denominators cleared. -/
theorem determinant_scale {a b C t r : K} (hr : r^2 = a * b)
    (h : (C + a * t) * (C + b * t) = 0) :
    (a + r)^2 * (C + r * t)^2 = (a - r)^2 * (C - r * t)^2 := by
  linear_combination 4 * a * r * h + 4 * r * t * (C + a * t) * hr

/-- The diagonal of a function supported on two equal levels cannot
have a nonzero norm under both required moment equations. -/
theorem equal_level {z s : K} (htwo : (2 : K) ≠ 0)
    (h : z * s = -s) (k : z^2 * s = -s) : s = 0 := by
  apply (mul_eq_zero.mp (show 2 * s = 0 by
    linear_combination k + (1 - z) * h)).resolve_left
  exact htwo

/-- The signed determinant distinguishes the two ordered arrays.
One cubing changes its sign when its square is minus one. -/
theorem orientation_power {d : K} (hd : d^2 = -1) (m : ℕ) :
    d ^ (3 ^ m) = (-1 : K) ^ m * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ 3 m, mul_comm (3 ^ m), pow_mul, show d ^ 3 = -d by
      linear_combination d * hd, neg_pow, ih]
    rw [show (-1 : K) ^ (3 ^ m) = -1 from (Odd.pow (by decide : Odd (3 : ℕ))).neg_one_pow]
    rw [pow_succ]
    ring

end Sic4.TwoAnchor
