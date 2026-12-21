import Sic4.FourierCap

/-! The two endpoint sets cannot cover the opposite triples and all
ten exterior labels, even if some exterior labels count at both ends. -/

namespace Sic4.FourierTail
open IsLocalRing Finset

/-- The indicated triple in a pair of disjoint ordered triples. -/
def side (u : (Bool × Fin 3) ↪ Label) (r : Bool) : Fin 3 ↪ Label where
  toFun i := u (r, i)
  inj' := fun _ _ h => congrArg Prod.snd (u.injective h)

/-- Labels outside both triples. -/
def exterior (u : (Bool × Fin 3) ↪ Label) : Finset Label := univ \ univ.map u

variable {K : Type} [Field K] {V : ValuationSubring K}

/-- Cross-block endpoints account for the six labels of the two triples.
If each exterior label were an endpoint somewhere, the two sets of
capacity seven would cover all sixteen labels. -/
theorem no_cover [CharZero (ResidueField V)] {R : Reciprocal K (1/5)}
    {u : (Bool × Fin 3) ↪ Label} {e k : Bool → ResidueField V}
    (he : ∀ r, (e r)^2 + e r + 1 = 0)
    (hk : ∀ r, 15 * k r * (1 - k r) = 4)
    (hi : ∀ r, Interior R (side u r) (e r) (k r))
    (cross : ∀ r i, u (!r, i) ∈ endpoints R (side u r) (e r))
    (hits : ∀ q ∈ exterior u, ∃ r, q ∈ endpoints R (side u r) (e r)) : False := by
  let E := fun r => endpoints R (side u r) (e r)
  have bound (r : Bool) : (E r).card ≤ 7 := (hi r).endpoint_bound (he r) (hk r)
  have covers : (univ : Finset Label) ⊆ E false ∪ E true := by
    intro q hq
    apply mem_union.mpr
    by_cases h : q ∈ univ.map u
    · obtain ⟨⟨r,i⟩, _, rfl⟩ := mem_map.mp h
      cases r
      · exact Or.inr (cross true i)
      · exact Or.inl (cross false i)
    · obtain ⟨r,hr⟩ := hits q (mem_sdiff.mpr ⟨hq,h⟩)
      cases r
      · exact Or.inl hr
      · exact Or.inr hr
  have le := (card_le_card covers).trans (card_union_le _ _)
  rw [card_univ, show Fintype.card Label = 16 from Fintype.card_fin 16] at le
  have hf := bound false
  have ht := bound true
  omega

end Sic4.FourierTail
