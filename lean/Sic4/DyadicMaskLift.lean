import Sic4.DyadicSelectLift

/-! Separating the two classes of an edge by linear combinations of its two orientations. -/
namespace Sic4.Dyadic
open Finset

private theorem mask_values {R : Type} [CommRing R] (u v h a c r : R)
    (inv : h * (u - v) = 1) (pair : (1 + 2*a) * (1 + 2*c) = 1 + 4*r) :
    (∃ d : R, h * (u * (1 + 2*c) - v * (1 + 2*a)) = 1 + 2*d) ∧
    (∃ d : R, h * ((1 + 2*a) - (1 + 2*c)) = 4*d) := by
  constructor
  · refine ⟨h * (u*c - v*a), ?_⟩
    linear_combination inv
  · refine ⟨h * (a + a*c - r), ?_⟩
    linear_combination -h * pair

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- The two masks reconstruct the forward edge. Each mask is one modulo
two on its own class and zero modulo four on the other class. -/
theorem mask_lift (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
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
    ∃ (A B : Fin 16 → R) (p r h g : R),
      (∀ x, f (A x) = f p * edge T q i j x + f r * edge T q j i x) ∧
      (∀ x, f (B x) = f h * edge T q i j x + f g * edge T q j i x) ∧
      (∀ x, f (A x + u * B x) = edge T q i j x) ∧
      (∀ x ∈ s, (∃ d : R, A x = 1 + 2*d) ∧ (∃ d : R, B x = 4*d)) ∧
      (∀ x ∈ t, (∃ d : R, B x = 1 + 2*d) ∧ (∃ d : R, A x = 4*d)) := by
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
  have forward (x : Fin 16) : f (y x) = edge T q i j x := by
    rcases cover x with xs|xt
    · rw [fs x xs, hs x xs]
    · rw [ft x xt, ht x xt]
  have backward (x : Fin 16) : f (z x) = edge T q j i x := by
    rcases cover x with xs|xt
    · rw [rs x xs]; exact hc x xs
    · rw [rt x xt]; exact hd x xt
  let A (x : Fin 16) := h * (u * z x - v * y x)
  let B (x : Fin 16) := h * (y x - z x)
  refine ⟨A, B, -(h*v), h*u, h, -h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← forward, ← backward]
    simp only [A, map_mul, map_sub, map_neg]
    ring
  · intro x
    rw [← forward, ← backward]
    simp only [B, map_mul, map_sub, map_neg]
    ring
  · intro x
    rw [← forward]
    apply congrArg f
    dsimp only [A, B]
    linear_combination y x * hh
  · intro x xs
    dsimp only [A, B]
    rw [fs x xs, rs x xs]
    exact mask_values u v h _ _ _ hh (ps x xs)
  · intro x xt
    dsimp only [A, B]
    rw [ft x xt, rt x xt]
    have pair := pt x xt
    rw [mul_comm (1 + 2 * b x)] at pair
    obtain ⟨odd, k, hk⟩ := mask_values u v h _ _ _ hh pair
    refine ⟨odd, u*v*k, ?_⟩
    linear_combination u * v * hk

end Sic4.Dyadic
