import Sic4.DyadicFiveBorder
import Sic4.DyadicFiveZero

/-! The first nonzero alternating form on five labels, with its border. -/
namespace Sic4.Dyadic
open Matrix

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K]

set_option maxHeartbeats 800000 in
/-- In characteristic two, the vanishing alternating four-minor expresses
its middle entry in terms of its two border coordinates. -/
theorem alternating_minor (p t m a b : F)
    (zero : (!![0,p,t,1; p,0,m,a; t,m,0,b; 1,a,b,(0 : F)]).det = 0) :
    m = p * b + a * t := by
  have e : (m - p * b + a * t)^2 = 0 := by
    calc
      _ = (!![0,-p,-t,1; p,0,m,a; t,-m,0,b; -1,-a,-b,(0 : F)]).det := by
        rw [det_succ_row_zero]
        simp [Fin.sum_univ_four, det_fin_three, submatrix_apply, Fin.succAbove]
        ring
      _ = 0 := by simpa only [CharTwo.neg_eq] using zero
  have eq := sq_eq_zero_iff.mp e
  rw [← sub_eq_zero, sub_add_eq_sub_sub, CharTwo.sub_eq_add _ (a * t)]
  exact eq

/-- The first divided matrix is nonzero and is a single alternating pair
with the prescribed border vector. -/
theorem five_first {φ : R →+* F} {f : R →+* K}
    (ker : ∀ x, φ x = 0 → (2 : R) ∣ x) (inj : Function.Injective f)
    (D : FiveData φ f) :
    ∃ (p : Fin 5 → F) (r : Fin 5), p r ≠ 0 ∧ p D.s = 0 ∧
      ∀ i j, φ (D.G i j) = p i * D.z j + D.z i * p j := by
  have two : φ (2 : R) = 0 := by rw [map_ofNat, CharTwo.two_eq_zero]
  have zero (i : Fin 5) : φ (D.G i i) = 0 := by rw [D.diag, two]
  have symm (i j : Fin 5) : φ (D.G i j) = φ (D.G j i) := by
    by_cases h : i = j
    · rw [h]
    have eq : φ (D.G i j) + φ (D.G j i) = 0 := by
      simpa [two] using congrArg φ (D.opp i j h)
    rwa [← CharTwo.sub_eq_add, sub_eq_zero] at eq
  let p (i : Fin 5) := φ (D.G i D.s)
  have form (i j : Fin 5) : φ (D.G i j) = p i * D.z j + D.z i * p j := by
    have e := five_border inj D D.G 2 (NeZero.ne _) two D.blk D.s i j D.s i j
    rw [zero, zero, zero, D.zs, symm D.s i, symm D.s j, symm j i] at e
    exact alternating_minor (p i) (p j) (φ (D.G i j)) (D.z i) (D.z j) e
  have active : ∃ r, p r ≠ 0 := by
    by_contra! none
    have even (i j : Fin 5) : ∃ x : R, D.G i j = 2 * x := by
      apply ker
      simp [form, none]
    choose M hM using even
    have lift (i j : Fin 5) : D.H (D.l i) (D.l j) = f (4 * M i j) := by
      rw [D.blk, hM, ← mul_assoc, show (2 : R) * 2 = 4 by ring]
    have four : (4 : R) ≠ 0 := by
      rw [show (4 : R) = 2 * 2 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    have red : φ (4 : R) = 0 := by
      rw [show (4 : R) = 2 * 2 by ring, map_mul, two, zero_mul]
    apply five_zero (fun i j => φ (M i j)) D.z D.s D.zs
    · intro i
      have e : M i i = 1 := by
        apply mul_left_cancel₀ (NeZero.ne (2 : R))
        rw [← hM, D.diag, mul_one]
      rw [e, map_one]
    · intro i j h
      have e : M i j + M j i + D.G i j * D.G j i = 1 := by
        apply mul_left_cancel₀ (NeZero.ne (2 : R))
        linear_combination D.opp i j h - hM i j - hM j i
      have vanish : φ (D.G i j) = 0 := by rw [hM, map_mul, two, zero_mul]
      simpa [vanish] using congrArg φ e
    · exact fun i j k l => five_border inj D M 4 four red lift D.s i j D.s k l
  obtain ⟨r, hr⟩ := active
  exact ⟨p, r, hr, zero D.s, form⟩

end Sic4.Dyadic
