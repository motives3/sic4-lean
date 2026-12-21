import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-! Reversing an edge with a prescribed unit residue. -/

namespace Sic4.Dyadic

open Finset

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K]

/-- The factor left after subtracting one from the forward and reverse
product and dividing by four. Both endpoints contribute an extra five. -/
def endpoint (i j x : Fin 16) : R :=
  1 + (if x = i then 5 else 0) + (if x = j then 5 else 0)

/-- An eight-element group containing both endpoints or neither has
zero total endpoint correction on reduction. -/
theorem endpoint_zero (φ : R →+* F) (s : Finset (Fin 16)) (i j : Fin 16)
    (count : s.card = 8) (both : i ∈ s ↔ j ∈ s) :
    φ (∑ x ∈ s, endpoint i j x) = 0 := by
  have eight : (8 : F) = 0 := by
    rw [show (8 : F) = 4 + 4 by ring, CharTwo.add_self_eq_zero]
  simp only [endpoint, sum_add_distrib, sum_ite_eq', sum_const, count,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one, both, map_add, map_ofNat, eight, zero_add]
  exact CharTwo.add_self_eq_zero _

/-- Reverse an edge on a group with common leading unit. The product
identity holds in the coefficient ring even for a noninjective map. -/
theorem reverse_lift [CharZero K] (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (ij : i ≠ j) (u v : R) (uv : u * v = 1)
    (s : Finset (Fin 16)) (a : Fin 16 → R)
    (front : ∀ x ∈ s, f (u * (1 + 2 * a x)) = q * T i x * T x j * T j i) :
    ∃ c : Fin 16 → R,
      (∀ x ∈ s, f (v * (1 + 2 * c x)) = q * T j x * T x i * T i j) ∧
      (∀ x ∈ s, (1 + 2 * a x) * (1 + 2 * c x) = 1 + 4 * endpoint i j x) := by
  have hu (x : Fin 16) : IsUnit (1 + 2 * a x) := by
    apply units
    rw [map_add, map_one, map_mul, map_ofNat, CharTwo.two_eq_zero, zero_mul, add_zero]
    exact one_ne_zero
  choose b hb using fun x => (hu x).exists_right_inv
  let c (x : Fin 16) := b x * (2 * endpoint i j x - a x)
  have hc (x : Fin 16) : (1 + 2 * a x) * (1 + 2 * c x) = 1 + 4 * endpoint i j x := by
    unfold c
    linear_combination 2 * (2 * endpoint i j x - a x) * hb x
  refine ⟨c, ?_, fun x _ => hc x⟩
  intro x hx
  have nz : f (u * (1 + 2 * a x)) ≠ 0 :=
    (IsUnit.map f ((isUnit_of_mul_eq_one _ _ uv).mul (hu x))).ne_zero
  apply mul_left_cancel₀ nz
  rw [← map_mul, mul_mul_mul_comm u _ v, uv, one_mul, hc, front x hx]
  calc
    _ = q ^ 2 * (T i j * T j i) * (T i x * T x i) * (T j x * T x j) := by
      rw [sq, opp i j ij, map_add, map_one, map_mul, map_ofNat]
      by_cases xi : x = i
      · subst x
        rw [diag, ← pow_two, sq, opp j i ij.symm]
        rw [endpoint, if_pos rfl, if_neg ij, add_zero, map_add, map_one, map_ofNat]
        norm_num
      by_cases xj : x = j
      · subst x
        rw [diag, ← pow_two, sq, opp i j ij]
        rw [endpoint, if_neg ij.symm, if_pos rfl, add_zero, map_add, map_one, map_ofNat]
        norm_num
      rw [opp i x (Ne.symm xi), opp j x (Ne.symm xj)]
      simp only [endpoint, if_neg xi, if_neg xj, add_zero, map_one]
      norm_num
    _ = _ := by ring

end Sic4.Dyadic
