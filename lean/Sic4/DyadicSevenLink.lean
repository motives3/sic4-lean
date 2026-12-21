import Sic4.DyadicFiveArray
import Sic4.DyadicSevenPairs
import Sic4.DyadicSevenFlat
import Sic4.DyadicBinaryGraph

/-! The seven-label obstruction on a binary edge. -/

namespace Sic4.Dyadic

open Finset

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- A binary edge cannot have the prescribed binary row profiles on
its entire residue-one class. -/
theorem seven_link (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2 : R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (i j : Fin 16) (ij : i ≠ j) (y z : Fin 16 → R) (u v : R)
    (hy : ∀ x, f (y x) = edge T q i j x) (hz : ∀ x, f (z x) = edge T q j i x)
    (by' : BinaryValues φ y u) (bz : BinaryValues φ z v)
    (inv : ∀ x, φ (y x) * φ (z x) = 1)
    (rows : ∀ k, k ≠ i → φ (y k) = 1 → ∃ t : F, t ^ 2 = t ∧ (k = j → t = 1) ∧
      ∀ x, ∃ c d : R, markedArray T q i k x = f c ∧ markedArray T q i x k = f d ∧
        φ c = (φ (z x) - 1) * t ∧ φ d = (φ (y x) - 1) * t) : False := by
  obtain ⟨s, t, a, b, dis, cover, hi, hj, nt, ss, ha, hb⟩ :=
    binary_lifts φ ker units f inj T q sq diag opp i j ij y u hy by'
  obtain ⟨cs, _, _, _, pair, _⟩ :=
    two_edge φ units f inj T q sq rank diag opp i j ij s t dis cover hi hj nt
      u by'.2.1 by'.1 a b ha hb
  have ends (m : Fin 16) (hm : m ∈ s) (h : m = i ∨ m = j) : a m = 2 := by
    have eq : 1 + 2 * a m = (1 + 2 * 2 : R) := by
      apply inj
      rw [ha m hm, edge, map_add, map_one, map_mul, map_ofNat]
      rcases h with rfl | rfl <;> rw [diag] <;> linear_combination q ^ 2 * opp _ _ ij + sq
    exact mul_left_cancel₀ (NeZero.ne (2 : R)) (add_left_cancel eq)
  obtain ⟨l, r, el, li, ls, mark, one⟩ := seven_pairs φ s i j hi hj ij cs a
    (ends i hi (.inl rfl)) (ends j hj (.inr rfl)) pair
  have yl (m : Fin 7) : φ (y (l m)) = 1 := (ss _).mp (ls m)
  have zl (m : Fin 7) : φ (z (l m)) = 1 := by
    have h := inv (l m)
    rwa [yl, one_mul] at h
  choose p hp using fun m => rows (l m) (li m) (yl m)
  choose c d cd using fun m x => (hp m).2.2 x
  have entry (m n : Fin 7) : ∃ w, markedArray T q i (l m) (l n) = f (2 * w) := by
    have even : φ (c m (l n)) = 0 := by
      rw [(cd m (l n)).2.2.1, zl, sub_self, zero_mul]
    obtain ⟨w, hw⟩ := ker _ even
    exact ⟨w, (cd m (l n)).1.trans (congrArg f hw)⟩
  choose G blk using entry
  have gd (m : Fin 7) : G m m = 2 := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    apply inj
    rw [← blk, marked_diag T q sq diag opp i _ (li m), map_mul, map_ofNat]
    ring
  have go (m n : Fin 7) (mn : m ≠ n) : G m n + G n m + 2 * G m n * G n m = 2 := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    apply inj
    have h := marked_opposite T q sq opp i _ _ (li m) (li n) (el.ne mn)
    dsimp only at h
    rw [blk, blk] at h
    simp only [map_mul, map_add, map_ofNat] at h ⊢
    linear_combination h
  have col (m : Fin 7) : G m r = a (l m) := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    apply inj
    rw [← blk, mark]
    have cyc : markedArray T q i (l m) j = edge T q i j (l m) - 1 := by
      simp only [markedArray, Matrix.of_apply, li, ij.symm, or_self, if_false, edge]
      ring
    rw [cyc, ← ha _ (ls m), map_add, map_one, add_sub_cancel_left]
  obtain ⟨x, hx⟩ := bz.2.2.2
  have nx : φ (z x) ≠ 1 := hx.symm ▸ bz.2.1
  have ny : φ (y x) ≠ 1 := by
    intro h
    have e := inv x
    rw [h, one_mul] at e
    exact nx e
  have xi : x ≠ i := by
    intro h
    have hi' : z i = 1 + 2 * 2 := by
      apply inj
      rw [hz, edge, diag, map_add, map_one, map_mul, map_ofNat]
      linear_combination q ^ 2 * opp i j ij + sq
    apply nx
    rw [h, hi', map_add, map_one, map_mul, map_ofNat, CharTwo.two_eq_zero, zero_mul, add_zero]
  have nq : q ≠ 0 := by
    intro h
    rw [h] at sq
    norm_num at sq
  have zero := seven_flat φ ker f inj comp (markedArray T q i)
    (marked_array_rank T rank i q nq (diag i) opp) l (Matrix.of G) blk gd go p
    (fun m => (hp m).1) r ((hp r).2.1 mark) x (marked_diag T q sq diag opp i x xi)
    (fun m => c m x) (fun m => d m x) (fun m => (cd m x).1) (fun m => (cd m x).2.1)
    (φ (z x) - 1) (φ (y x) - 1) (sub_ne_zero.mpr nx) (sub_ne_zero.mpr ny)
    (fun m => (cd m x).2.2.1) (fun m => (cd m x).2.2.2)
  simp only [Matrix.of_apply, col] at zero
  exact one_ne_zero (one.symm.trans zero)

end Sic4.Dyadic
