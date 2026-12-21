import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The mixed component bound when equality in the size inequality is
allowed at six and twelve labels. -/

namespace Sic4.DyadSplit
open Finset

/-- In a nontrivial partition with a mixed component, some component
has factor ranks two and dyad rank three. -/
theorem odd_budget {α : Type} (P : Finset α) (r c s n : α → ℕ)
    (pos : ∀ a ∈ P, 1 ≤ r a ∧ 1 ≤ c a)
    (factor : ∀ a ∈ P, r a + c a ≤ s a + 1)
    (size : ∀ a ∈ P, 2 * s a ≤ n a ∧ (2 * s a = n a → n a = 6 ∨ n a = 12))
    (total : ∑ a ∈ P, n a ≤ 16)
    (row : ∀ a ∈ P, r a = 1 → 5 ≤ ∑ b ∈ P, r b)
    (col : ∀ a ∈ P, c a = 1 → 5 ≤ ∑ b ∈ P, c b)
    (two : P.card = 2 → ∀ a ∈ P, 2 ≤ r a ∧ 2 ≤ c a)
    (many : 2 ≤ P.card) (both : ∃ a ∈ P, 2 ≤ r a ∧ 2 ≤ c a) :
    ∃ a ∈ P, r a = 2 ∧ c a = 2 ∧ s a = 3 := by
  classical
  by_contra fail
  have each (a) (ha : a ∈ P) : 3 ≤ n a := by
    have hp := pos a ha
    have hf := factor a ha
    have hs := size a ha
    omega
  have mixed (a) (ha : a ∈ P) (h : 2 ≤ r a ∧ 2 ≤ c a) : 9 ≤ n a := by
    have bad : ¬(r a = 2 ∧ c a = 2 ∧ s a = 3) := fun e => fail ⟨a,ha,e⟩
    have hf := factor a ha
    have hs := size a ha
    omega
  have ne : P.card ≠ 2 := by
    intro k
    have bound := sum_le_sum (s := P) fun a ha => mixed a ha (two k a ha)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, k] at bound
    omega
  -- The chosen mixed component leaves at most seven labels for the others.
  obtain ⟨a,ha,h⟩ := both
  have large := mixed a ha h
  have rest : (P.erase a).card = 2 := by
    have low := sum_le_sum (s := P.erase a) fun b hb => each b (mem_of_mem_erase hb)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at low
    rw [← sum_erase_add _ _ ha] at total
    have card := card_erase_of_mem ha
    omega
  obtain ⟨b,d,bd,eq⟩ := card_eq_two.mp rest
  have hb : b ∈ P := mem_of_mem_erase (a := a) (by rw [eq]; simp)
  have hd : d ∈ P := mem_of_mem_erase (a := a) (by rw [eq]; simp)
  have split (f : α → ℕ) : ∑ i ∈ P, f i = f b + f d + f a := by
    rw [← sum_erase_add _ _ ha,eq,sum_insert (by simpa using bd : b ∉ ({d} : Finset α)),
      sum_singleton]
  rw [split] at total
  have unit (i) (hi : i ∈ P) (small : n i ≤ 4) : r i = 1 ∧ c i = 1 := by
    have hp := pos i hi
    have hf := factor i hi
    have hs := size i hi
    omega
  have nb := each b hb
  have nd := each d hd
  obtain ⟨rb,cb⟩ := unit b hb (by omega)
  obtain ⟨rd,cd⟩ := unit d hd (by omega)
  have tr := row b hb rb
  have tc := col b hb cb
  rw [split,rb,rd] at tr
  rw [split,cb,cd] at tc
  have hf := factor a ha
  have hs := size a ha
  omega

end Sic4.DyadSplit
