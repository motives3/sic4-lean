import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Two

/-! The two quotient constraints on the first divided block. -/
namespace Sic4.Dyadic

variable {F ι : Type} [Field F]

/-- An alternating sum of two outer products with independent prescribed
left and right factors must vanish. The first pivot needs a nonzero
left coordinate. This also applies in characteristic two. -/
theorem first_quotient_zero (u v b d : ι → F) (i j : ι)
    (hu : u i ≠ 0)
    (ind : u i * v j - u j * v i ≠ 0)
    (diag : ∀ k, u k * b k + d k * v k = 0)
    (alt : ∀ k l, u k * b l + d k * v l + (u l * b k + d l * v k) = 0)
    (x y : ι) : u x * b y + d x * v y = 0 := by
  let c := d i / u i
  have di : d i = c * u i := (div_mul_cancel₀ _ hu).symm
  have bi : b i = -(c * v i) := by
    apply mul_left_cancel₀ hu
    linear_combination diag i - v i * di
  have row (k : ι) : u i * (b k + c * v k) + v i * (d k - c * u k) = 0 := by
    linear_combination alt i k - u k * bi - v k * di
  have dj : d j = c * u j := by
    apply mul_left_cancel₀ ind
    linear_combination u i * diag j - u j * row j
  have bj : b j = -(c * v j) := by
    apply mul_left_cancel₀ hu
    linear_combination row j - v i * dj
  have row' (k : ι) : u j * (b k + c * v k) + v j * (d k - c * u k) = 0 := by
    linear_combination alt j k - u k * bj - v k * dj
  have dx : d x = c * u x := by
    apply mul_left_cancel₀ ind
    linear_combination u i * row' x - u j * row x
  have by' : b y = -(c * v y) := by
    apply mul_left_cancel₀ ind
    linear_combination v j * row y - v i * row' y
  linear_combination u x * by' + v y * dx

/-- Two distinct values different from the mark give a unit minor for
the shifted reciprocal directions in characteristic two. -/
theorem shifted_independent [CharP F 2] (s x y : F)
    (hs : s ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (sx : s ≠ x) (sy : s ≠ y) (xy : x ≠ y) :
    (x + s) * (y⁻¹ + s⁻¹) - (y + s) * (x⁻¹ + s⁻¹) ≠ 0 := by
  have h (z : F) (ne : s ≠ z) : z + s ≠ 0 := by
    intro eq
    exact ne (by linear_combination eq - CharTwo.add_self_eq_zero z)
  have f : (x + s) * (y⁻¹ + s⁻¹) - (y + s) * (x⁻¹ + s⁻¹) =
      (x + s) * (y + s) * (x - y) / (s * x * y) := by
    field_simp
    ring
  rw [f]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (h x sx) (h y sy))
    (sub_ne_zero.mpr xy)) (mul_ne_zero (mul_ne_zero hs hx) hy)

end Sic4.Dyadic
