import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-! Selection of the five nonmarked labels with a prescribed neighbor. -/
namespace Sic4.Dyadic
open Finset

/-- Among at least six labels satisfying a predicate, choose five that
avoid the mark and include a given different label. -/
theorem five_pick (i j : Fin 16) (ij : i ≠ j) (P : Fin 16 → Prop)
    (hi : P i) (hj : P j) (p : Fin 6 → Fin 16) (hp : Function.Injective p)
    (inside : ∀ a, P (p a)) :
    ∃ l : Fin 5 → Fin 16, Function.Injective l ∧ (∀ a, l a ≠ i) ∧ (∀ a, P (l a)) ∧
      ∃ s, l s = j := by
  classical
  let S := univ.filter P
  have large : 6 ≤ S.card := by
    have sub : univ.image p ⊆ S := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, inside a⟩
    simpa [card_image_of_injective _ hp] using card_le_card sub
  have mi : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have mj : j ∈ S.erase i := mem_erase.mpr ⟨ij.symm, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have four : 4 ≤ ((S.erase i).erase j).card := by
    rw [card_erase_of_mem mj, card_erase_of_mem mi]
    omega
  obtain ⟨U, part, size⟩ := exists_subset_card_eq four
  have notin : j ∉ U := fun h => (mem_erase.mp (part h)).1 rfl
  let V := insert j U
  have card : Fintype.card V = 5 := by
    rw [Fintype.card_coe, show V = insert j U by rfl, card_insert_of_notMem notin, size]
  let e : Fin 5 ≃ V := (Fintype.equivFinOfCardEq card).symm
  have sub (a : Fin 5) : (e a).val ∈ S.erase i := by
    rcases mem_insert.mp (e a).property with eq | h
    · exact eq.symm ▸ mj
    · exact (mem_erase.mp (part h)).2
  refine ⟨fun a => (e a).val, Subtype.val_injective.comp e.injective,
    fun a => (mem_erase.mp (sub a)).1, fun a => (mem_filter.mp (mem_erase.mp (sub a)).2).2,
    e.symm ⟨j, mem_insert_self _ _⟩, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

end Sic4.Dyadic
