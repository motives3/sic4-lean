import Sic4.DyadPatterns

namespace Sic4.DyadSplit
open Finset

variable {α : Type}

/-- In four parts, if the two extra factor dimensions occur together,
that part has a three-dimensional dyad span. -/
theorem mixed_four_budget (P : Finset α) (r c s n : α → ℕ)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a + 1 ≤ n a)
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b)
    (k : P.card = 4) (mix : ∃ a ∈ P, 2 ≤ r a ∧ 2 ≤ c a) :
    ∃ a ∈ P, r a = 2 ∧ c a = 2 ∧ s a = 3 := by
  classical
  obtain ⟨a,ha,hr,hc⟩ := mix
  refine ⟨a,ha,?_⟩
  have rest (d : α → ℕ) (m : ℕ) (hd : ∀ b ∈ P, m ≤ d b) :
      3 * m + d a ≤ ∑ b ∈ P, d b := by
    rw [← sum_erase_add _ _ ha]
    have bound := sum_le_sum (s := P.erase a) fun b hb => hd b (mem_of_mem_erase hb)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem ha, k] at bound
    exact Nat.add_le_add_right bound _
  obtain ⟨tr,tc⟩ := four_budget P r c s n pos factor size total row col k
  have br := rest r 1 (fun b hb => (pos b hb).1)
  have bc := rest c 1 (fun b hb => (pos b hb).2)
  have bn := rest n 3 (by
    intro b hb
    have hp := pos b hb
    have hf := factor b hb
    have hs := size b hb
    omega)
  have hf := factor a ha
  have hs := size a ha
  omega

end Sic4.DyadSplit
