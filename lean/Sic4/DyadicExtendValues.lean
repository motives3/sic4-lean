import Sic4.DyadicBinaryEdge

/-! Transporting a binary edge across an edge with constant residue. -/

namespace Sic4.Dyadic

open Finset

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K] [CharZero K]

/-- If the first edge reduces to one everywhere, the third edge has
the same residue at every label as the second edge. -/
theorem extend_values (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (z y : Fin 16 → R) (u : R) (hz : ∀ x, f (z x) = edge T q i j x)
    (one : ∀ x, φ (z x) = 1) (hy : ∀ x, f (y x) = edge T q j k x)
    (bin : BinaryValues φ y u) :
    ∃ w : Fin 16 → R, (∀ x, f (w x) = edge T q i k x) ∧ BinaryValues φ w u ∧
      (∀ x, φ (w x) = φ (y x)) := by
  obtain ⟨d, hd⟩ := (units (z k) (by rw [one]; exact one_ne_zero)).exists_right_inv
  have ud : φ d = 1 := by
    have eq := congrArg φ hd
    rwa [map_mul, one, one_mul, map_one] at eq
  have tri : edge T q k i j = f (z k) := by
    rw [hz]
    unfold edge
    ring
  let w (x : Fin 16) := d * (z x * y x - (if x = j then 20 else 0))
  have lift (x : Fin 16) : f (w x) = edge T q i k x := by
    have corr : f (if x = j then 20 else 0) = (if x = j then 20 else 0) := by
      split
      · exact map_ofNat f 20
      · exact map_zero f
    unfold w
    rw [map_mul, map_sub, map_mul, hz, hy, corr,
      edge_chain_corrected T q sq diag opp i j k ij jk ik, add_sub_cancel_right,
      tri, ← mul_assoc, ← map_mul, mul_comm d, hd, map_one, one_mul]
  have red (x : Fin 16) : φ (w x) = φ (y x) := by
    have corr : φ (if x = j then 20 else 0) = 0 := by
      split
      · rw [show (20 : R) = 10 + 10 by ring, map_add, CharTwo.add_self_eq_zero]
      · exact map_zero φ
    unfold w
    rw [map_mul, ud, one_mul, map_sub, map_mul, one, one_mul, corr, sub_zero]
  refine ⟨w, lift, ?_, red⟩
  simpa only [BinaryValues, red] using bin

end Sic4.Dyadic
