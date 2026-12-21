import Sic4.DyadicAdjacent
import Sic4.DyadicLift

/-! Exact divisibility of the skew edge products. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- If the closing edge is one modulo two at the middle label, the
skew cross moment is a multiple of sixteen in the local ring. -/
theorem skew_cross (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (h g e : R) (val : f (1+2*e) = edge T q k i j) :
    ∃ r : R, (∑ x, (f h * (edge T q i j x - edge T q j i x)) *
        (f g * (edge T q j k x - edge T q k j x))) = 16 * f r := by
  obtain ⟨c,hc,pc⟩ := reverse_lift φ units f T q sq diag opp k i ik.symm 1 1
    (one_mul 1) {j} (fun _ => e)
    (by intro x hx; rw [mem_singleton.mp hx, one_mul]; exact val)
  have hc' : f (1+2*c j) = edge T q i k j := by
    simpa only [one_mul] using hc j (mem_singleton_self j)
  have p : e + c j = 2*(endpoint k i j - e*c j) := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    linear_combination pc j (mem_singleton_self j)
  have p' := congrArg f p
  simp only [map_add, map_mul, map_ofNat] at p'
  obtain ⟨l,m,n⟩ := adjacent_moments T q sq rank diag opp i j k ij jk ik
  have b : (∑ x, edge T q j i x * edge T q k j x) = 4*(5+5*edge T q i k j) := by
    simpa only [mul_comm (edge T q k j _)] using
      (adjacent_moments T q sq rank diag opp k j i jk.symm ij.symm ik.symm).1
  refine ⟨5*h*g*(endpoint k i j - e*c j), ?_⟩
  have pull (x : Fin 16) :
      f h * (edge T q i j x - edge T q j i x) * (f g * (edge T q j k x - edge T q k j x)) =
      (f h*f g) * ((edge T q i j x * edge T q j k x - edge T q i j x * edge T q k j x)
        - (edge T q j i x * edge T q j k x - edge T q j i x * edge T q k j x)) := by ring
  simp_rw [pull]
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, l, m, n, b, ← val, ← hc']
  simp only [map_mul, map_add, map_one, map_ofNat]
  linear_combination 40 * f h * f g * p'

end Sic4.Dyadic
