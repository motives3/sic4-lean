import Sic4.Basic
import Mathlib.Data.Finset.Card

/-! Propagating a property through disjoint triples. -/

namespace Sic4.Seven

open Finset

/-- On at least seven labels, a property of triples that passes to
every disjoint triple follows from a single instance. -/
theorem spread (C : Finset Label) (hc : 7 ≤ C.card) (p : Finset Label → Prop)
    (step : ∀ A B : Finset Label, A ⊆ C → B ⊆ C → A.card = 3 → B.card = 3 →
      Disjoint A B → p A → p B)
    (seed : ∃ A : Finset Label, A ⊆ C ∧ A.card = 3 ∧ p A) :
    ∀ A : Finset Label, A ⊆ C → A.card = 3 → p A := by
  obtain ⟨A, ac, ca, pa⟩ := seed
  intro B bc cb
  induction A using (measure (fun S : Finset Label => (S \ B).card)).wf.induction with
  | h A ih =>
    by_cases eq : A = B
    · exact eq ▸ pa
    have na : ¬ A ⊆ B := fun h => eq (eq_of_subset_of_card_le h (by omega))
    have nb : ¬ B ⊆ A := fun h => eq (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨x, xa, xb⟩ := Finset.not_subset.mp na
    obtain ⟨y, yb, ya⟩ := Finset.not_subset.mp nb
    let D := insert y (A.erase x)
    have dc : D ⊆ C := insert_subset (bc yb) ((erase_subset x A).trans ac)
    have cd : D.card = 3 := by
      have ny : y ∉ A.erase x := fun hy => ya (mem_erase.mp hy).2
      rw [show D = insert y (A.erase x) by rfl, card_insert_of_notMem ny,
        card_erase_of_mem xa, ca]
    have room : 3 ≤ (C \ insert y A).card := by
      rw [card_sdiff_of_subset (insert_subset (bc yb) ac), card_insert_of_notMem ya]
      omega
    obtain ⟨U, part, cu⟩ := exists_subset_card_eq room
    have uc : U ⊆ C := fun _ h => (mem_sdiff.mp (part h)).1
    have au : Disjoint A U := disjoint_left.mpr fun _ ma mu =>
      (mem_sdiff.mp (part mu)).2 (mem_insert_of_mem ma)
    have ud : Disjoint U D := disjoint_left.mpr fun _ mu md =>
      (mem_sdiff.mp (part mu)).2 (insert_subset_insert y (erase_subset x A) md)
    have pd : p D := step U D uc dc cu cd ud (step A U ac uc ca cu au pa)
    have smaller : (D \ B).card < (A \ B).card := by
      apply card_lt_card
      apply ssubset_iff_exists_subset_erase.mpr
      refine ⟨x, mem_sdiff.mpr ⟨xa, xb⟩, ?_⟩
      intro z hz
      obtain ⟨zd, zb⟩ := mem_sdiff.mp hz
      have h := (mem_insert.mp zd).resolve_left (fun e => zb (e.symm ▸ yb))
      exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_sdiff.mpr ⟨(mem_erase.mp h).2, zb⟩⟩
    exact ih D smaller dc cd pd

end Sic4.Seven
