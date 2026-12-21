import Sic4.SevenMoment

/-! Extending tests from triples of distinct labels to three arbitrary vectors. -/

noncomputable section
namespace Sic4.Seven

open Finset Matrix

/-- At each of the three extensions at least four labels remain
available, even when two distinct labels have already been fixed. -/
theorem fill_triples (S : SIC) (C : Finset Label) (hc : 6 ≤ C.card)
    (P : Test → Prop)
    (fill : ∀ (g : Test) (D : Finset Label), 4 ≤ D.card →
      (∀ i ∈ D, P (lin (S.v i) * g)) → ∀ z : Vec, P (lin z * g))
    (zero : ∀ J : Finset Label, J ⊆ C → J.card = 3 → P (mon S J))
    (u v w : Vec) : P (lin u * lin v * lin w) := by
  rw [mul_assoc]
  refine fill _ C (by omega) ?_ u
  intro i hi
  rw [mul_left_comm]
  refine fill _ (C.erase i) (by rw [card_erase_of_mem hi]; omega) ?_ v
  intro j hj
  rw [mul_comm (lin (S.v i)) (lin w), mul_left_comm]
  refine fill _ ((C.erase i).erase j) ?_ ?_ w
  · rw [card_erase_of_mem hj, card_erase_of_mem hi]
    omega
  intro k hk
  obtain ⟨ji, jc⟩ := mem_erase.mp hj
  obtain ⟨kj, hk'⟩ := mem_erase.mp hk
  obtain ⟨ki, kc⟩ := mem_erase.mp hk'
  have sub : ({k, j, i} : Finset Label) ⊆ C :=
    insert_subset kc (insert_subset jc (singleton_subset_iff.mpr hi))
  simpa only [mon, prod_insert (show k ∉ ({j, i} : Finset Label) by simp [kj, ki]),
    prod_insert (show j ∉ ({i} : Finset Label) by simp [ji]), prod_singleton] using
    zero {k, j, i} sub (by simp [kj, ki, ji])

end Sic4.Seven
