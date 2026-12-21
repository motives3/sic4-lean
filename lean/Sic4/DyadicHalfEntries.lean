import Sic4.DyadicHalfData
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-! Entrywise arithmetic of the marked first quotient. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K]
  {φ : R →+* F} {f : R →+* K} {T : Matrix (Fin 16) (Fin 16) K} {q : R}

omit [IsDomain R] [NeZero (2:R)] [CharP F 2] in
private theorem half_entry (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (unity : φ q = 1) (w : K) (unit : ∃ t, f t = w ∧ φ t = 1) :
    ∃ b : R, f (2 * b) = f q * w - 1 := by
  obtain ⟨t,rfl,ht⟩ := unit
  obtain ⟨b,hb⟩ := ker (q * t - 1) (by rw [map_sub,map_mul,map_one,unity,ht,mul_one,sub_self])
  exact ⟨b,by rw [← hb,map_sub,map_one,map_mul]⟩

omit [CharP F 2] in
private theorem opposite_half (inj : Function.Injective f) (sq : q ^ 2 = 5)
    (x y : R) (u v : K) (hx : f (2*x) = f q * u - 1)
    (hy : f (2*y) = f q * v - 1) (pr : u * v = 1) :
    x + y + 2 * x * y = 2 := by
  have e : (2*x + 1) * (2*y + 1) = q ^ 2 := by
    apply inj
    rw [map_mul,map_add,map_add,map_one,hx,hy,sub_add_cancel,sub_add_cancel,map_pow]
    linear_combination (f q) ^ 2 * pr
  rw [sq] at e
  apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
  linear_combination e

/-- Only the undivided contact data are needed to obtain the three
matrices and the congruence between the two orientations. -/
theorem half_entries (h : HalfData φ f T q)
    (ker : ∀ x, φ x = 0 → (2:R) ∣ x) (inj : Function.Injective f) :
    ∃ (G : Matrix (Fin 7) (Fin 7) R) (X Y : Matrix (Fin 3) (Fin 3) R),
    (∀ i j, f (2 * G i j) = f q * T (h.e i) (h.e j) - 1) ∧
    (∀ i, G i i = 2) ∧
    (∀ i j, i ≠ j → G i j + G j i + 2 * G i j * G j i = 2) ∧
    (∀ i j, f (2 * X i j) = f q * T (h.e (near i)) (h.z j) - 1) ∧
    (∀ i j, f (2 * Y i j) = f q * T (h.z i) (h.e (near j)) - 1) ∧
    (∀ i j, φ (X i j) = φ (Y j i)) ∧ (∀ i, X i 1 = G (near i) 3) := by
  choose g hg using fun i j => half_entry ker h.unity _ (h.same i j)
  choose x hx using fun i j => half_entry ker h.unity _ (h.forwards i j)
  choose y hy using fun i j => half_entry ker h.unity _ (h.backwards j i)
  refine ⟨Matrix.of g, Matrix.of x, Matrix.of y, hg, ?_, ?_, hx, hy, ?_, ?_⟩
  · intro i
    change g i i = 2
    apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
    apply inj
    rw [hg,h.diag,← sq,← map_pow,h.sq,← map_one f,← map_sub]
    congr 1
    ring
  · intro i j ij
    exact opposite_half inj h.sq _ _ _ _ (hg i j) (hg j i)
      (h.opp _ _ (fun he => ij (h.distinct he)))
  · intro i j
    have e := opposite_half inj h.sq _ _ _ _ (hx i j) (hy j i) (h.opp _ _ (h.apart i j))
    have z : φ 2 = 0 := by
      rw [show (2 : R) = 1 + 1 by ring,map_add,map_one,CharTwo.add_self_eq_zero]
    have w := congrArg φ e
    simp only [map_add,map_mul,z,zero_mul,add_zero] at w
    change φ (x i j) = φ (y j i)
    linear_combination w - CharTwo.add_self_eq_zero (φ (y j i))
  · intro i
    change x i 1 = g (near i) 3
    apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
    apply inj
    rw [hx,hg,h.center]

end Sic4.Dyadic
