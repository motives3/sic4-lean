import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose

/-! Division of a three-coordinate product with one residual row direction. -/
namespace Sic4.Dyadic

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- If the right factor has a normalized common row direction modulo two,
dividing the product by two preserves its factorization through three coordinates. -/
theorem divide_rank_one (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (G : Matrix (Fin 7) (Fin 7) R) (U : Matrix (Fin 7) (Fin 3) R)
    (V : Matrix (Fin 3) (Fin 7) R) (eq : ∀ i j, 2 * G i j = (U * V) i j)
    (c : Fin 7) (hc : φ (V 2 c) = 1)
    (line : ∀ k j, φ (V k j) = φ (V k c) * φ (V 2 j)) :
    ∃ X : Matrix (Fin 7) (Fin 3) R, ∃ Y : Matrix (Fin 3) (Fin 7) R, G = X * Y := by
  have entries (i j : Fin 7) :
      2 * G i j = U i 0 * V 0 j + (U i 1 * V 1 j + U i 2 * V 2 j) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ] using eq i j
  have even (k : Fin 3) (j : Fin 7) :
      ∃ y : R, V k j - V k c * V 2 j = 2 * y := by
    apply ker
    rw [map_sub, map_mul, line k j, sub_self]
  have last (i : Fin 7) :
      ∃ x : R, U i 0 * V 0 c + (U i 1 * V 1 c + U i 2) = 2 * x := by
    apply ker
    simpa [map_ofNat, hc, CharTwo.two_eq_zero] using congrArg φ (entries i c).symm
  choose y hy using even
  choose x hx using last
  let X : Matrix (Fin 7) (Fin 3) R := Matrix.of fun i => ![U i 0, U i 1, x i]
  let Y : Matrix (Fin 3) (Fin 7) R := Matrix.of fun k j => ![y 0 j, y 1 j, V 2 j] k
  refine ⟨X, Y, ?_⟩
  ext i j
  have prod : (X * Y) i j = U i 0 * y 0 j + (U i 1 * y 1 j + x i * V 2 j) := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ, X, Y]
  rw [prod]
  apply mul_left_cancel₀ (NeZero.ne (2 : R))
  linear_combination entries i j + U i 0 * hy 0 j + U i 1 * hy 1 j + V 2 j * hx i

/-- A rank bound over an extension field gives a factorization over the
ring itself when divisibility is total. No denominator is introduced. -/
theorem integral_factor {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (f : R →+* K) (inj : Function.Injective f) (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (G : Matrix (Fin 7) (Fin 7) R) (rk : (G.map f).rank ≤ 3) :
    ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V := by
  have factor : ∀ (n : ℕ) (A : Matrix (Fin 7) (Fin 7) R), (A.map f).rank ≤ n →
      ∃ U : Matrix (Fin 7) (Fin n) R, ∃ V : Matrix (Fin n) (Fin 7) R, A = U * V := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A bound
      by_cases zero : ∀ i j, A i j = 0
      · exact ⟨0, 0, by ext i j; simp [zero]⟩
      push_neg at zero
      obtain ⟨i, j, nz⟩ := zero
      have pivot (s : Finset (Fin 7)) : ∃ c, ∀ k ∈ s, A i c ∣ A i k := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert a s _ hs =>
          obtain ⟨c, hc⟩ := hs
          rcases comp (A i a) (A i c) with ac | ca
          · refine ⟨a, ?_⟩
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | m
            · exact dvd_refl _
            · exact dvd_trans ac (hc k m)
          · refine ⟨c, ?_⟩
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | m
            · exact ca
            · exact hc k m
      obtain ⟨c, hc⟩ := pivot Finset.univ
      have quot (k : Fin 7) : ∃ y, A i k = A i c * y := hc k (Finset.mem_univ _)
      choose y hy using quot
      have ne : f (A i c) ≠ 0 := by
        intro h
        have z : A i c = 0 := inj (h.trans (map_zero f).symm)
        exact nz ((hy j).trans (by rw [z, zero_mul]))
      let B : Matrix (Fin 7) (Fin 7) R := Matrix.of fun a b => A a b - A a c * y b
      have strict : (B.map f).rank < (A.map f).rank := by
        rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
        apply Submodule.finrank_lt_finrank_of_lt
        apply lt_of_le_not_ge
        · apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          have col : (B.map f).col k = (A.map f).col k - f (y k) • (A.map f).col c := by
            funext m
            change f (A m k - A m c * y k) = f (A m k) - f (y k) * f (A m c)
            rw [map_sub, map_mul, mul_comm (f (y k))]
          rw [col]
          exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self k))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self c)))
        · intro rev
          have vanish (v : Fin 7 → K)
              (hv : v ∈ Submodule.span K (Set.range (B.map f).col)) : v i = 0 := by
            induction hv using Submodule.span_induction with
            | mem _ hv =>
              obtain ⟨b, rfl⟩ := hv
              change f (A i b - A i c * y b) = 0
              rw [← hy b, sub_self, map_zero]
            | zero => rfl
            | add _ _ _ _ hx hy => rw [Pi.add_apply, hx, hy, zero_add]
            | smul _ _ _ hx => rw [Pi.smul_apply, hx, smul_zero]
          exact ne (vanish _ (rev (Submodule.subset_span (Set.mem_range_self c))))
      cases n with
      | zero => exact (Nat.not_lt_zero _ (lt_of_lt_of_le strict bound)).elim
      | succ m =>
        obtain ⟨X, Y, hXY⟩ := ih m (Nat.lt_succ_self m) B
          (Nat.le_of_lt_succ (lt_of_lt_of_le strict bound))
        let U : Matrix (Fin 7) (Fin (m + 1)) R := Matrix.of fun a => Fin.cons (A a c) (X a)
        let V : Matrix (Fin (m + 1)) (Fin 7) R := Matrix.of (Fin.cons y Y)
        refine ⟨U, V, ?_⟩
        ext a b
        have hb : A a b - A a c * y b = (X * Y) a b := congrArg (fun Z => Z a b) hXY
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simpa [U, V, Matrix.mul_apply] using (sub_eq_iff_eq_add'.mp hb)
  exact factor 3 G rk

end Sic4.Dyadic
