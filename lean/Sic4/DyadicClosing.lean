import Sic4.DyadicAdjacent

/-! Completing the third edge on a common class of triangle values. -/
namespace Sic4.Dyadic
open Finset

variable {R F K : Type} [CommRing R] [Field F] [CharP F 2] [Field K]

/-- Two normalized lifts on consecutive edges determine a normalized lift
on the third edge, including the three possible endpoint labels. -/
theorem closing_lift (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (s : Finset (Fin 16)) (u v w e : R) (inv : u * v * w = 1)
    (he : f (1 + 2 * e) = edge T q i j k)
    (a b : Fin 16 → R) (ha : ∀ x ∈ s, f (u * (1 + 2 * a x)) = edge T q i j x)
    (hb : ∀ x ∈ s, f (v * (1 + 2 * b x)) = edge T q j k x) :
    ∃ c : Fin 16 → R, ∀ x ∈ s, f (w * (1 + 2 * c x)) = edge T q k i x := by
  have coeff (x : Fin 16) : ∃ m : R, f (1 + 2 * m) =
      5 * (T i x * T x i) * (T j x * T x j) * (T k x * T x k) := by
    by_cases xi : x = i
    · subst x
      refine ⟨12, ?_⟩
      rw [diag, ← pow_two, sq, opp j i ij.symm, opp k i ik.symm]
      norm_num [map_ofNat]
    by_cases xj : x = j
    · subst x
      refine ⟨12, ?_⟩
      rw [diag, ← pow_two, sq, opp i j ij, opp k j jk.symm]
      norm_num [map_ofNat]
    by_cases xk : x = k
    · subst x
      refine ⟨12, ?_⟩
      rw [diag, ← pow_two, sq, opp i k ik, opp j k jk]
      norm_num [map_ofNat]
    refine ⟨2, ?_⟩
    rw [opp i x (Ne.symm xi), opp j x (Ne.symm xj), opp k x (Ne.symm xk)]
    norm_num [map_ofNat]
  have prod (x : Fin 16) : ∃ d : R, f (1 + 2 * d) =
      edge T q i j x * edge T q j k x * edge T q k i x := by
    obtain ⟨m, hm⟩ := coeff x
    refine ⟨m + e + 2 * m * e, ?_⟩
    rw [show 1 + 2 * (m + e + 2 * m * e) = (1 + 2 * m) * (1 + 2 * e) by ring,
      map_mul, hm, he, ← sq]
    unfold edge
    ring
  have solve (x : Fin 16) : ∃ c : R, x ∈ s →
      f (w * (1 + 2 * c)) = edge T q k i x := by
    obtain ⟨d, hd⟩ := prod x
    let h := a x + b x + 2 * a x * b x
    have hu : IsUnit (1 + 2 * h) := units _ (by
      simp [map_ofNat, show (2 : F) = 0 from CharTwo.two_eq_zero])
    obtain ⟨z, hz⟩ := hu.exists_left_inv
    have div : 1 + 2 * (z * (d - h)) = z * (1 + 2 * d) := by linear_combination -hz
    have left : w * z * (u * (1 + 2 * a x)) * (v * (1 + 2 * b x)) = 1 := by
      calc
        _ = u * v * w * (z * (1 + 2 * h)) := by dsimp [h]; ring
        _ = 1 := by rw [hz, inv, one_mul]
    refine ⟨z * (d - h), ?_⟩
    intro hx
    rw [div, ← mul_assoc, map_mul, hd, ← ha x hx, ← hb x hx, ← mul_assoc,
      ← mul_assoc, ← map_mul, ← map_mul, left, map_one, one_mul]
  exact ⟨fun x => (solve x).choose, fun x => (solve x).choose_spec⟩

end Sic4.Dyadic
