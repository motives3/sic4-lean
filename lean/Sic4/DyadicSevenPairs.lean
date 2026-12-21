import Sic4.DyadicDeviation
import Mathlib.Data.Fintype.EquivFin

/-! Relabeling seven entries after removal of a marked endpoint. -/

namespace Sic4.Dyadic

open Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- Erase the first endpoint and retain the second as a marked label.
The elementary pair sum is unchanged on reduction. -/
theorem seven_pairs (φ : R →+* F) (s : Finset (Fin 16)) (i j : Fin 16)
    (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) (card : s.card = 8)
    (a : Fin 16 → R) (ai : a i = 2) (aj : a j = 2) (pair : φ (pairs s a) = 1) :
    ∃ (l : Fin 7 → Fin 16) (r : Fin 7), Function.Injective l ∧
      (∀ k, l k ≠ i) ∧ (∀ k, l k ∈ s) ∧ l r = j ∧
      pairs (univ : Finset (Fin 7)) (fun k => φ (a (l k))) = 1 := by
  let t := s.erase i
  have size : Fintype.card t = 7 := by
    rw [Fintype.card_coe, show t = s.erase i by rfl, card_erase_of_mem hi, card]
  let e : Fin 7 ≃ t := (Fintype.equivFinOfCardEq size).symm
  let l (k : Fin 7) := (e k).val
  have mj : j ∈ t := mem_erase.mpr ⟨ij.symm, hj⟩
  let r := e.symm ⟨j, mj⟩
  have mark : l r = j := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨l, r, Subtype.val_injective.comp e.injective,
    fun k => (mem_erase.mp (e k).property).1, fun k => (mem_erase.mp (e k).property).2,
    mark, ?_⟩
  have split (b : Fin 16 → R) : (∑ x ∈ s, b x) = b i + ∑ k, b (l k) := by
    have reindex : (∑ k, b (l k)) = ∑ x ∈ t, b x :=
      (e.sum_comp fun u => b u.val).trans (sum_coe_sort t b)
    rw [reindex]
    exact (add_sum_erase s b hi).symm
  have changePairs : pairs s a =
      pairs univ (fun k => a (l k)) + a (l r) * ∑ k, a (l k) := by
    have old := sum_square_pairs s a
    rw [split a, split (fun x => a x ^ 2), show a i = a (l r) by rw [mark, ai, aj]] at old
    have new := sum_square_pairs univ (fun k => a (l k))
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination new - old
  rw [changePairs, map_add, map_mul, mark, aj, map_ofNat, CharTwo.two_eq_zero,
    zero_mul, add_zero] at pair
  simpa only [pairs, map_sum, map_mul] using pair

end Sic4.Dyadic
