import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

/-! Half-size independent sets in the transposition graph on four letters. -/
namespace Sic4
open Equiv Equiv.Perm

private theorem quartet_card : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private theorem quartet_flip (A : Finset (Equiv.Perm (Fin 4))) (ha : A.card = 12)
    (free : ∀ g ∈ A, ∀ i j : Fin 4, i ≠ j → g * Equiv.swap i j ∉ A)
    (i j : Fin 4) (hn : i ≠ j) (g : Equiv.Perm (Fin 4)) :
    Equiv.swap i j * g ∈ A ↔ g ∉ A := by
  have move (f : Equiv.Perm (Fin 4)) (hf : f ∈ A) : Equiv.swap i j * f ∉ A := by
    have e := free f hf (f⁻¹ i) (f⁻¹ j) (f⁻¹.injective.ne hn)
    simpa only [mul_swap_eq_swap_mul, apply_inv_self] using e
  have h : A.image (fun f => Equiv.swap i j * f) = Aᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_compl.mpr (move k hk)
    · rw [Finset.card_image_of_injective A (fun _ _ he => mul_left_cancel he),
        Finset.card_compl, quartet_card, ha]
  constructor
  · exact fun hg h => move g h hg
  · intro hg
    have hm := Finset.mem_compl.mpr hg
    rw [← h] at hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    simpa [← mul_assoc] using hk

/-- A common right translation identifies any two size-twelve sets
that avoid all transposition edges. -/
theorem quartet_translate (A B : Finset (Equiv.Perm (Fin 4))) (ha : A.card = 12)
    (hb : B.card = 12)
    (fa : ∀ g ∈ A, ∀ i j : Fin 4, i ≠ j → g * Equiv.swap i j ∉ A)
    (fb : ∀ g ∈ B, ∀ i j : Fin 4, i ≠ j → g * Equiv.swap i j ∉ B) :
    ∃ r : Equiv.Perm (Fin 4), ∀ g, g ∈ A ↔ g*r ∈ B := by
  have ex : ∃ r : Equiv.Perm (Fin 4), 1 ∈ A ↔ r ∈ B := by
    by_cases h : 1 ∈ A
    · obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
      exact ⟨r, iff_of_true h hr⟩
    · obtain ⟨r, hr⟩ := Finset.card_pos.mp
        (show 0 < Bᶜ.card by rw [Finset.card_compl, quartet_card, hb]; decide)
      exact ⟨r, iff_of_false h (Finset.mem_compl.mp hr)⟩
  obtain ⟨r, hr⟩ := ex
  refine ⟨r, fun g => ?_⟩
  induction g using Equiv.Perm.swap_induction_on with
  | one => rwa [one_mul]
  | swap_mul f i j hn ih =>
      rw [mul_assoc, quartet_flip A ha fa i j hn, quartet_flip B hb fb i j hn,
        not_congr ih]

end Sic4
