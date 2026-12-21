import Sic4.DyadicTwoEdge
import Sic4.DyadicSelector
import Sic4.DyadicAdjacent

/-! Lifting the normalized difference on the two residue classes of an edge. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- The normalized edge difference lifts the indicator of the second class.
Its first correction vanishes on the first class and recovers the forward
deviation on the second class, after reduction. -/
theorem select_edge (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (ij : i ≠ j)
    (s t : Finset (Fin 16)) (dis : Disjoint s t) (all : s ∪ t = univ)
    (u : R) (diff : φ u ≠ 1) (nz : φ u ≠ 0)
    (a b : Fin 16 → R)
    (hs : ∀ x ∈ s, f (1+2*a x) = edge T q i j x)
    (ht : ∀ x ∈ t, f (u*(1+2*b x)) = edge T q i j x) :
    ∃ (h : R) (w : Fin 16 → R),
       (∀ x, f h * (edge T q i j x - edge T q j i x) =
        f ((if x ∈ t then 1 else 0) + 2 * w x)) ∧
       (∀ x ∈ s, φ (w x) = 0) ∧ (∀ x ∈ t, φ (w x) = φ (b x)) := by
  obtain ⟨v,uv⟩ := (units _ nz).exists_right_inv
  obtain ⟨c,hc,ps⟩ := reverse_lift φ units f T q sq diag opp i j ij 1 1 (one_mul 1) s a
    (by simpa only [one_mul, edge] using hs)
  obtain ⟨d,hd,pt⟩ := reverse_lift φ units f T q sq diag opp i j ij u v uv t b ht
  simp only [one_mul] at hc
  have ne : φ (u - v) ≠ 0 := by
    rw [map_sub]
    apply sub_ne_zero.mpr
    intro same
    apply residue_sq_ne _ diff
    have eq : φ u * φ v = 1 := by rw [← map_mul, uv, map_one]
    rw [← same] at eq
    simpa only [pow_two] using eq
  obtain ⟨h,hh⟩ := (units _ ne).exists_left_inv
  have cover (x : Fin 16) : x ∈ s ∨ x ∈ t := by
    exact mem_union.mp (by rw [all]; exact mem_univ x)
  let y (x : Fin 16) := if x ∈ s then 1 + 2 * a x else u * (1 + 2 * b x)
  let z (x : Fin 16) := if x ∈ s then 1 + 2 * c x else v * (1 + 2 * d x)
  have st (x : Fin 16) (xt : x ∈ t) : x ∉ s := fun xs => Finset.disjoint_left.mp dis xs xt
  have fs (x : Fin 16) (xs : x ∈ s) : y x = 1+2*a x := if_pos xs
  have ft (x : Fin 16) (xt : x ∈ t) : y x = u*(1+2*b x) := if_neg (st x xt)
  have rs (x : Fin 16) (xs : x ∈ s) : z x = 1+2*c x := if_pos xs
  have rt (x : Fin 16) (xt : x ∈ t) : z x = v*(1+2*d x) := if_neg (st x xt)
  obtain ⟨w,ws,wt⟩ := selector φ s t cover u v h hh a b c d (endpoint i j) y z fs ft rs rt ps pt
  refine ⟨h,w,?_,fun x xs => (ws x xs).2,fun x xt => (wt x xt).2⟩
  intro x
  have forward : f (y x) = edge T q i j x := by
    rcases cover x with xs|xt
    · rw [fs x xs, hs x xs]
    · rw [ft x xt, ht x xt]
  have backward : f (z x) = edge T q j i x := by
    rcases cover x with xs|xt
    · rw [rs x xs]; exact hc x xs
    · rw [rt x xt]; exact hd x xt
  rw [← forward, ← backward, ← map_sub, ← map_mul]
  by_cases xt : x ∈ t
  · rw [if_pos xt, (wt x xt).1]
  · have xs := (cover x).resolve_right xt
    rw [if_neg xt, zero_add, (ws x xs).1]

end Sic4.Dyadic
