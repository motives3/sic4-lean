import Sic4.DyadicNoSix
import Mathlib.Data.Fintype.EquivFin

/-! A cardinal bound for the component of a binary edge. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

open Finset

/-- An edge of the binary graph belongs to a complete bipartite
component with at most five vertices. The union of the two open
neighborhoods equals the component. -/
theorem binary_size_five (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (s : Finset (Fin 16))
    (vertices : ∀ x, x ∈ s ↔ Binary φ f T q i x ∨ Binary φ f T q j x) :
    let B := Binary φ f T q
    (∀ x, ¬ (B i x ∧ B j x)) ∧
    (∀ x y, B i x → (B x y ↔ B j y)) ∧
    (∀ x y, B j x → (B x y ↔ B i y)) ∧ s.card ≤ 5 := by
  obtain ⟨ds,h,g,_⟩ := binary_component φ ker units f inj T q sq rank diag opp i j b
  refine ⟨ds,h,g,?_⟩
  by_contra! hsize
  obtain ⟨t,sub,size⟩ := Finset.exists_subset_card_eq
    (show 6 ≤ s.card by omega)
  let e : Fin 6 ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,size])).symm
  apply binary_no_six φ ker units f inj T q sq rank diag opp comp i j b
    (fun a => (e a).val) (Subtype.val_injective.comp e.injective)
  exact fun a => (vertices _).mp (sub (e a).property)

end Sic4.Dyadic
