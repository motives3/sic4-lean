import Sic4.DyadicBinaryEdge

/-! Reversal of a binary residue table without an injectivity assumption. -/
namespace Sic4.Dyadic
open Finset

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K] [CharZero K]

/-- Reversing an edge preserves binarity and inverts every residue,
even if the coefficient map into the ambient field is not injective. -/
theorem binary_reverse (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (ij : i ≠ j) (y : Fin 16 → R) (u : R)
    (hy : ∀ x, f (y x) = edge T q i j x) (bin : BinaryValues φ y u) :
    ∃ (z : Fin 16 → R) (v : R), (∀ x, f (z x) = edge T q j i x) ∧
      BinaryValues φ z v ∧ (∀ x, φ (y x) * φ (z x) = 1) := by
  obtain ⟨nu, du, vals, witness⟩ := bin
  obtain ⟨v, hv⟩ := (units u nu).exists_right_inv
  have inv : φ u * φ v = 1 := by rw [← map_mul, hv, map_one]
  have lift (x : Fin 16) : ∃ t : R, f t = edge T q j i x ∧ φ (y x) * φ t = 1 := by
    have nz : φ (y x) ≠ 0 := by
      rcases vals x with e | e
      · exact e.symm ▸ one_ne_zero
      · exact e.symm ▸ nu
    obtain ⟨w, hw⟩ := (units (y x) nz).exists_right_inv
    have front : ∀ l ∈ ({x} : Finset (Fin 16)),
        f (y x * (1 + 2 * (0 : R))) = q * T i l * T l j * T j i := by
      intro l hl
      rw [mem_singleton.mp hl, mul_zero, add_zero, mul_one]
      exact hy x
    obtain ⟨c, hc, _⟩ := reverse_lift φ units f T q sq diag opp i j ij
      (y x) w hw {x} (fun _ => 0) front
    refine ⟨w * (1 + 2 * c x), hc x (mem_singleton_self x), ?_⟩
    rw [← map_mul, ← mul_assoc, hw, one_mul, map_add, map_one, map_mul, map_ofNat,
      CharTwo.two_eq_zero, zero_mul, add_zero]
  choose z hz pair using lift
  have corr (x : Fin 16) (e : φ (y x) = φ u) : φ (z x) = φ v := by
    apply mul_left_cancel₀ nu
    rw [inv, ← e, pair]
  refine ⟨z, v, hz, ⟨?_, ?_, ?_, ?_⟩, pair⟩
  · intro h
    rw [h, mul_zero] at inv
    exact zero_ne_one inv
  · intro h
    rw [h, mul_one] at inv
    exact du inv
  · intro x
    rcases vals x with e | e
    · left
      simpa only [e, one_mul] using pair x
    · exact Or.inr (corr x e)
  · obtain ⟨x, e⟩ := witness
    exact ⟨x, corr x e⟩

end Sic4.Dyadic
