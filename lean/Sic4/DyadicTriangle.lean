import Sic4.DyadicSeven
import Sic4.DyadicChord

/-! A direct obstruction in terms of oriented triangles before dephasing. -/
namespace Sic4.Dyadic
open Matrix

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
    [Field F] [CharP F 2] [Field K]

/-- At three successive labels with pole order two on each marked forward
pair, there cannot be three more labels with all nine mixed residues one.
The marked contacts are arbitrary before diagonal similarity. -/
theorem order_two_obstruction (φ : R →+* F) (f : R →+* K)
    (ker : ∀ x, φ x = 0 → (2:R) ∣ x) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (inj : Function.Injective f) (T : Matrix (Fin 16) (Fin 16) K)
    (q : R) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = f q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (a : Fin 16) (e z : Fin 3 → Fin 16) (ie : Function.Injective e)
    (iz : Function.Injective z) (ae : ∀ i, a ≠ e i) (az : ∀ i, a ≠ z i)
    (apart : ∀ i j, e i ≠ z j)
    (contact : ∀ i j, ∃ t,
      f t = T a (e i) * T (e i) (z j) * T (z j) a ∧ φ t = 1)
    (pole : ∀ i j, i < j → ∃ t,
      f t = f 4 * (T a (z i) * T (z i) (z j) * T (z j) a) ∧ φ t ≠ 0) : False := by
  have two : φ 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring,map_add,map_one,CharTwo.add_self_eq_zero]
  have four : φ 4 = 0 := by
    rw [show (4 : R) = 2 * 2 by ring,map_mul,two,zero_mul]
  have n4 : f 4 ≠ 0 := by
    intro w
    have e4 := inj (w.trans (map_zero f).symm)
    rw [show (4 : R) = 2 * 2 by ring] at e4
    exact (mul_ne_zero two_ne_zero two_ne_zero) e4
  have unity : φ q = 1 := by
    have w : φ q ^ 2 = 1 := by
      rw [← map_pow,sq,show (5:R) = 4+1 by ring,map_add,four,map_one,zero_add]
    have zq : (φ q - 1)^2 = 0 := by
      linear_combination w - CharTwo.add_self_eq_zero (φ q) + CharTwo.add_self_eq_zero (1:F)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zq)
  let l := fun i => if a = i then 1 else T a i
  let r := fun i => if a = i then 1 else T i a
  let S := diagonal l * T * diagonal r
  have lr (i) : l i * r i = 1 := by
    by_cases h : a = i
    · simp [l,r,h]
    · simp only [l,r,if_neg h]
      exact opp a i h
  have entry (i j) : S i j = l i * T i j * r j := by
    simp [S,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have edge (i) (h : a ≠ i) : S a i = 1 ∧ S i a = 1 := by
    simp [entry,l,r,h,opp _ _ h]
  have sc (i j) (hi : a ≠ i) (hj : a ≠ j) : S i j = T a i * T i j * T j a := by
    simp only [entry,l,r,if_neg hi,if_neg hj]
  have rk : S.rank ≤ 4 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans rank)
  have fwd (i j) (ij : i < j) : ∃ t, f t = f 4 * S (z i) (z j) ∧ φ t ≠ 0 := by
    rw [sc _ _ (az _) (az _)]
    exact pole i j ij
  apply seven_excluded φ f ker units inj S q rk
  refine ⟨a,e,z,ie,iz,apart,fun i => edge _ (ae i),fun i => edge _ (az i),
    sq,unity,?_,?_,?_,4,4,4,4,⟨four,four,four⟩,⟨n4,n4,n4⟩,rfl,dvd_refl _,
    fwd 0 1 (by decide),fwd 1 2 (by decide),fwd 0 2 (by decide)⟩
  · intro i
    rw [entry,diag,mul_right_comm,lr,one_mul]
  · intro i j ij
    calc
      S i j * S j i = l i * r i * (l j * r j) * (T i j * T j i) := by
        rw [entry,entry]
        ring
      _ = 1 := by rw [lr,lr,opp i j ij,one_mul,one_mul]
  · intro i j
    rw [sc _ _ (ae i) (az j)]
    exact contact i j

end Sic4.Dyadic
