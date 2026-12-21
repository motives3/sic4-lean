import Sic4.DyadicAdjacent
import Sic4.DyadicSelector

/-! Compatibility of the first deviations on an oriented triangle. -/
namespace Sic4.Dyadic
open Finset

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- On a common residue class away from the three endpoints the sum of
the normalized first deviations is independent of the exterior label. -/
theorem cycle_const (φ : R →+* F) (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (t : Finset (Fin 16)) (hi : i ∉ t) (hj : j ∉ t) (hk : k ∉ t)
    (u v w : R) (nu : φ u ≠ 0) (nv : φ v ≠ 0) (nw : φ w ≠ 0)
    (a b c : Fin 16 → R)
    (ha : ∀ x ∈ t, f (u * (1 + 2 * a x)) = edge T q i j x)
    (hb : ∀ x ∈ t, f (v * (1 + 2 * b x)) = edge T q j k x)
    (hc : ∀ x ∈ t, f (w * (1 + 2 * c x)) = edge T q k i x) :
    ∃ z : F, ∀ x ∈ t, φ (a x) + φ (b x) + φ (c x) = z := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨0, by simp⟩
  have prod (x : Fin 16) (hx : x ∈ t) :
      f (u * v * w * ((1 + 2 * a x) * (1 + 2 * b x) * (1 + 2 * c x))) =
        5 * edge T q k i j := by
    have xi : x ≠ i := fun e => hi (e ▸ hx)
    have xj : x ≠ j := fun e => hj (e ▸ hx)
    have xk : x ≠ k := fun e => hk (e ▸ hx)
    have rev : edge T q i k x * edge T q k i x = 5 := by
      unfold edge
      linear_combination
        q ^ 2 * T x k * T k x * T i k * T k i * opp x i xi +
        q ^ 2 * T i k * T k i * opp x k xk + q ^ 2 * opp i k ik + sq
    rw [show u * v * w * ((1 + 2 * a x) * (1 + 2 * b x) * (1 + 2 * c x)) =
      u * (1 + 2 * a x) * (v * (1 + 2 * b x)) * (w * (1 + 2 * c x)) by ring,
      map_mul, map_mul, ha x hx, hb x hx, hc x hx,
      edge_chain T q sq diag opp i j k ij jk ik x xj, mul_assoc, rev, mul_comm]
  have ne : u * v * w ≠ 0 := by
    have h : φ (u * v * w) ≠ 0 := by
      rw [map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero nu nv) nw
    exact fun e => h (e ▸ map_zero φ)
  refine ⟨φ (a y) + φ (b y) + φ (c y), ?_⟩
  intro x hx
  have eq := mul_left_cancel₀ ne (inj ((prod x hx).trans (prod y hy).symm))
  let d (r : Fin 16) := a r * b r + a r * c r + b r * c r + 2 * a r * b r * c r
  have half : a x + b x + c x + 2 * d x = a y + b y + c y + 2 * d y := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    dsimp [d]
    linear_combination eq
  simpa [map_ofNat, CharTwo.two_eq_zero] using congrArg φ half

end Sic4.Dyadic
