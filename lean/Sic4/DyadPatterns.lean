import Sic4.DyadCounting

/-! Rank patterns forced by the sixteen-label bound. -/

namespace Sic4.DyadSplit
open Finset

variable {α : Type}

private theorem totals_ge_four (P : Finset α) (r c s n : α → ℕ)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b)
    (k : 4 ≤ P.card) : (∑ a ∈ P, r a) = 5 ∧ (∑ a ∈ P, c a) = 5 := by
  have lower (d : α → ℕ) (hd : ∀ a ∈ P, 1 ≤ d a)
      (one : ∀ a ∈ P, d a = 1 → 5 ≤ ∑ b ∈ P, d b) : 5 ≤ ∑ a ∈ P, d a := by
    by_contra small
    have two : ∀ a ∈ P, 2 ≤ d a := by
      intro a ha
      have h := hd a ha
      have ne : d a ≠ 1 := fun e => small (one a ha e)
      omega
    have bound := sum_le_sum two
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at bound
    omega
  have hr := lower r (fun a ha => (pos a ha).1) row
  have hc := lower c (fun a ha => (pos a ha).2) col
  have hf := sum_le_sum factor
  have hs := sum_le_sum size
  have counts := count_budget P r c s n pos factor size total row col (card_pos.mp (by omega))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ← mul_sum] at hf hs
  omega

/-- In a five-part cover all ten factor ranks equal one. -/
theorem five_budget (P : Finset α) (r c s n : α → ℕ)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b)
    (k : P.card = 5) : ∀ a ∈ P, r a = 1 ∧ c a = 1 := by
  obtain ⟨hr,hc⟩ := totals_ge_four P r c s n pos factor size total row col (by omega)
  have ones (d : α → ℕ) (hd : ∀ a ∈ P, 1 ≤ d a) (eq : (∑ a ∈ P, d a) = 5) :
      ∀ a ∈ P, 1 = d a := by
    apply (sum_eq_sum_iff_of_le hd).mp
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, k, eq]
  intro a ha
  exact ⟨(ones r (fun i hi => (pos i hi).1) hr a ha).symm,
    (ones c (fun i hi => (pos i hi).2) hc a ha).symm⟩

/-- Four parts force exactly one extra dimension on each side. -/
theorem four_budget (P : Finset α) (r c s n : α → ℕ)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b)
    (k : P.card = 4) : (∑ a ∈ P, r a) = 5 ∧ (∑ a ∈ P, c a) = 5 :=
  totals_ge_four P r c s n pos factor size total row col k.ge

/-- In two parts with both factor ranks at least two, at least one
dyad span has dimension three and both its factors have rank two. -/
theorem two_budget (P : Finset α) (r c s n : α → ℕ)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (low : ∀ a ∈ P, 2 ≤ r a ∧ 2 ≤ c a)
    (k : P.card = 2) : ∃ a ∈ P, r a = 2 ∧ c a = 2 ∧ s a = 3 := by
  by_contra fail
  have each : ∀ a ∈ P, 9 ≤ n a := by
    intro a ha
    have bad : ¬(r a = 2 ∧ c a = 2 ∧ s a = 3) := fun h => fail ⟨a,ha,h⟩
    have hl := low a ha
    have hf := factor a ha
    have hs := size a ha
    omega
  have bound := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, k] at bound
  omega

end Sic4.DyadSplit
