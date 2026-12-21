import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting bounds for a partition of the active dyads. -/

namespace Sic4.DyadSplit
open Finset

variable {α : Type}

/-- For three parts the row and column ranks each sum to at least five,
but the size bound allows a combined sum of at most nine. -/
theorem no_three_budget (P : Finset α) (r c s n : α → ℕ) (k : P.card = 3)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b) : False := by
  have lower (d : α → ℕ) (hd : ∀ a ∈ P, 1 ≤ d a)
      (one : ∀ a ∈ P, d a = 1 → 5 ≤ ∑ b ∈ P, d b) : 5 ≤ ∑ a ∈ P, d a := by
    by_contra small
    have two : ∀ a ∈ P, 2 ≤ d a := by
      intro a ha
      have h := hd a ha
      have ne : d a ≠ 1 := fun e => small (one a ha e)
      omega
    have bound := sum_le_sum two
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, k] at bound
    omega
  have hr := lower r (fun a ha => (pos a ha).1) row
  have hc := lower c (fun a ha => (pos a ha).2) col
  have hf := sum_le_sum factor
  have hs := sum_le_sum size
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ← mul_sum] at hf hs
  omega

/-- Each part needs at least three labels. Together with the three-part
obstruction this leaves four possible counts for a nonempty partition. -/
theorem count_budget (P : Finset α) (r c s n : α → ℕ)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b)
    (hn : P.Nonempty) : P.card = 1 ∨ P.card = 2 ∨ P.card = 4 ∨ P.card = 5 := by
  have each : ∀ a ∈ P, 3 ≤ n a := by
    intro a ha
    have h := pos a ha
    have hf := factor a ha
    have hs := size a ha
    omega
  have bound := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at bound
  have hp := card_pos.mpr hn
  have ne : P.card ≠ 3 := fun k => no_three_budget P r c s n k pos factor size total row col
  omega

end Sic4.DyadSplit
