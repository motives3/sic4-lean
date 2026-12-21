import Sic4.DyadicSkew
import Sic4.DyadicSkewSquare

/-! The two consecutive differences of normalized skew edges. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

theorem skew_delta (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (h g l e d c : R)
    (he : f (1+2*e) = edge T q i j k)
    (hd : f (1+2*d) = edge T q j k i)
    (hc : f (1+2*c) = edge T q k i j) :
    ∃ r : R, φ r = 0 ∧
      (∑ x, (f h * (edge T q i j x - edge T q j i x) - f g * (edge T q j k x - edge T q k j x)) *
        (f g * (edge T q j k x - edge T q k j x) - f l * (edge T q k i x - edge T q i k x))) =
        4 * f r := by
  obtain ⟨p,hp⟩ := skew_cross φ units f T q sq rank diag opp i j k ij jk ik h g c hc
  obtain ⟨s,hs⟩ := skew_cross φ units f T q sq rank diag opp j k i jk ik.symm ij.symm g l e he
  obtain ⟨t,ht⟩ := skew_cross φ units f T q sq rank diag opp k i j ik.symm ij jk.symm l h d hd
  have hh := skew_square T q sq rank diag opp j k jk (f g)
  let A (x : Fin 16) := f h * (edge T q i j x - edge T q j i x)
  let B (x : Fin 16) := f g * (edge T q j k x - edge T q k j x)
  let C (x : Fin 16) := f l * (edge T q k i x - edge T q i k x)
  refine ⟨2*2*(p-t+10*g^2+s), by simp [map_ofNat, CharTwo.two_eq_zero], ?_⟩
  change (∑ x, (A x - B x) * (B x - C x)) = _
  have split (x : Fin 16) : (A x - B x) * (B x - C x) =
      (A x * B x - C x * A x) - (B x * B x - B x * C x) := by ring
  simp_rw [split]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
  unfold A B C
  rw [hp,ht,hh,hs]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

end Sic4.Dyadic
