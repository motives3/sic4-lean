import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Weighted sums on a level of a cubic in characteristic three. -/

namespace Sic4.Marked

open scoped Classical

variable {K : Type*} [Field K] [CharP K 3] {α β r : K}

/-- Two distinct roots of the cubic have squared difference `β`. -/
theorem level_indicator (hβ : β ≠ 0) (hr : r ^ 3 = α + β * r)
    {x : K} (hx : x ^ 3 = α + β * x) :
    (if x = r then (1 : K) else 0) = 1 - (x - r) ^ 2 / β := by
  by_cases h : x = r
  · simp [h]
  have hchar : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hc : (x - r) ^ 3 = β * (x - r) := by
    linear_combination hx - hr - x * r * (x - r) * hchar
  have hs : (x - r) ^ 2 = β := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [← pow_succ]
    exact hc
  rw [if_neg h, hs, div_self hβ, sub_self]

/-- The first weighted moment determines the sum on each level when
the zeroth and second weighted moments vanish. -/
theorem level_sum {I : Type*} [Fintype I] (s f : I → K)
    (hβ : β ≠ 0) (hr : r ^ 3 = α + β * r)
    (hs : ∀ i, s i ^ 3 = α + β * s i)
    (h₀ : ∑ i, f i = 0) (h₂ : ∑ i, f i * s i ^ 2 = 0) :
    (∑ i ∈ Finset.univ.filter (fun i => s i = r), f i) =
      -r / β * ∑ i, f i * s i := by
  have hchar : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  calc
    _ = ∑ i, (if s i = r then f i else 0) := Finset.sum_filter _ _
    _ = ∑ i, ((1 - r ^ 2 / β) * f i - (1 / β) * (f i * s i ^ 2)
        + (-r / β) * (f i * s i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hsq : (s i - r) ^ 2 = s i ^ 2 + r * s i + r ^ 2 := by
        linear_combination -r * s i * hchar
      rw [show (if s i = r then f i else 0) =
          f i * (if s i = r then 1 else 0) by split <;> simp,
        level_indicator hβ hr (hs i), hsq]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h₀, h₂]
      simp

end Sic4.Marked
