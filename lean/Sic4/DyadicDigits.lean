import Sic4.DyadicEdge
import Sic4.DyadicCounts
import Sic4.DyadicDeviation
import Sic4.DyadicPartition

/-! Division in the local ring before passage to the residue field. -/
namespace Sic4.Dyadic
variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

theorem residue_sq_ne (z : F) (diff : z ≠ 1) : z^2 ≠ 1 := by
  intro eq
  have e : (z - 1)^2 = 0 := by
    linear_combination eq + (1 - z) * (CharTwo.two_eq_zero (R := F))
  exact diff (sub_eq_zero.mp (sq_eq_zero_iff.mp e))

/-- The sums of the deviations are divisible by two even when reduction to
the residue field loses more information than reduction modulo two. -/
theorem sum_halves (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (u v a b c d : R) (uv : u*v = 1) (diff : φ u ≠ 1)
    (one : 8 + 2*a + u*(8+2*b) = 20) (rev : 8 + 2*c + v*(8+2*d) = 20)
    (ac : ∃ h : R, a + c = 2*h) (bd : ∃ h : R, b + d = 2*h) :
    ∃ x y z w : R, a = 2*x ∧ b = 2*y ∧ c = 2*z ∧ d = 2*w := by
  have ne : φ (u - v) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    intro same
    apply residue_sq_ne _ diff
    rw [pow_two, same, ← same, show φ u * φ u = φ u * φ v by rw [same], ← map_mul, uv, map_one]
  obtain ⟨h,hh⟩ := ac
  obtain ⟨k,hk⟩ := bd
  obtain ⟨i,hi⟩ := (units _ ne).exists_left_inv
  let y := i * (6 - 2*u - 2*v - h - v*k)
  have by' : b = 2*y := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    dsimp [y]
    linear_combination i * one + i * rev - 2*i * hh - 2*i*v * hk - 2*b * hi
  let x := 3 - 2*u - u*y
  have ax : a = 2*x := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    dsimp [x]
    linear_combination one - 2*u * by'
  exact ⟨x,y,h-x,k-y,ax,by',by linear_combination hh - ax,by linear_combination hk - by'⟩

theorem divided_moments (φ : R →+* F) (u a b A B P Q x y : R)
    (nz : φ u ≠ 0)
    (ax : a = 2*x) (by' : b = 2*y)
    (asq : a^2 = A + 2*P) (bsq : b^2 = B + 2*Q)
    (one : 8 + 2*a + u*(8+2*b) = 20)
    (sq : 8 + 4*a + 4*A + u^2*(8+4*b+4*B) = 40) :
    φ x + φ u * φ y = 1 ∧
    (φ x = 1 → φ P + (φ u)^2 * φ Q = 1 + (φ u)^2) := by
  rw [ax,by'] at one sq
  rw [ax] at asq
  rw [by'] at bsq
  have t := NeZero.ne (2 : R)
  have h : x + u*y = 1 + 2*(1-u) := by
    apply mul_left_cancel₀ (mul_ne_zero t t)
    linear_combination one
  have l : 1 + x + 2*x^2 - P + u^2*(1 + y + 2*y^2 - Q) = 1 + 2*2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero t t) t)
    linear_combination sq + 4*asq + 4*u^2*bsq
  have f : φ x + φ u * φ y = 1 := by
    simpa [map_ofNat, CharTwo.two_eq_zero] using congrArg φ h
  refine ⟨f, fun hx => ?_⟩
  have hy : φ y = 0 := by
    apply (mul_eq_zero.mp _).resolve_left nz
    linear_combination f - hx
  have g := congrArg φ l
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow,
    CharTwo.two_eq_zero, hx, hy] at g
  linear_combination -g

end Sic4.Dyadic
