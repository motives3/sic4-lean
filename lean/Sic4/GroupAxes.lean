import Sic4.Basic
import Mathlib.Tactic.Linarith

/-! The sign-pattern obstruction for the three real equations in the
four-seed analysis. No angle branches or divisions by sines are used. -/
namespace Sic4.Seed
open Complex

def RealAxis (z : ℂ) : Prop := z = 1 ∨ z = -1
def ImagAxis (z : ℂ) : Prop := z = I ∨ z = -I

theorem unit_coordinates {z : ℂ} (h : normSq z = 1) : z.re^2 + z.im^2 = 1 := by
  simpa only [normSq_apply, sq] using h

theorem real_axis {z : ℂ} (hz : normSq z = 1) (h : z.im = 0) : RealAxis z := by
  have e := unit_coordinates hz
  rw [h, zero_pow (by decide : 2 ≠ 0), add_zero] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans (one_pow 2).symm) with ep | em
  · exact Or.inl (Complex.ext ep h)
  · exact Or.inr (by apply Complex.ext <;> simp [em, h])

theorem imag_axis {z : ℂ} (hz : normSq z = 1) (h : z.re = 0) : ImagAxis z := by
  have e := unit_coordinates hz
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans (one_pow 2).symm) with ep | em
  · exact Or.inl (Complex.ext h ep)
  · exact Or.inr (by apply Complex.ext <;> simp [em, h])

theorem unit_ne {z : ℂ} (hz : normSq z = 1) : z ≠ 0 := by
  intro e
  rw [e, map_zero] at hz
  exact zero_ne_one hz

private theorem unit_re_ne {z : ℂ} (hz : normSq z = 1) (h : z.im = 0) : z.re ≠ 0 := by
  intro q
  exact unit_ne hz (Complex.ext q h)

private theorem unit_im_ne {z : ℂ} (hz : normSq z = 1) (h : z.re = 0) : z.im ≠ 0 := by
  intro q
  exact unit_ne hz (Complex.ext h q)

/-- In the non-axis case, multiplying the three equations would give
the impossible equality 1 = -t³. -/
theorem axes (a b d : ℂ) (ha : normSq a = 1) (hb : normSq b = 1) (hd : normSq d = 1)
    (t : ℝ) (ht : 0 < t)
    (ab : a.im * b.im = t * a.re * b.re)
    (ad : a.re * d.im = -t * a.im * d.re)
    (bd : b.re * d.re = t * b.im * d.im) :
    (RealAxis a ∧ ImagAxis b ∧ RealAxis d) ∨ (ImagAxis a ∧ RealAxis b ∧ ImagAxis d) := by
  by_cases ai : a.im = 0
  · have ar := unit_re_ne ha ai
    rw [ai, zero_mul] at ab
    rw [ai, mul_zero, zero_mul] at ad
    exact Or.inl ⟨real_axis ha ai,
      imag_axis hb ((mul_eq_zero.mp ab.symm).resolve_left (mul_ne_zero ht.ne' ar)),
      real_axis hd ((mul_eq_zero.mp ad).resolve_left ar)⟩
  by_cases ar : a.re = 0
  · rw [ar, mul_zero, zero_mul] at ab
    rw [ar, zero_mul] at ad
    exact Or.inr ⟨imag_axis ha ar, real_axis hb ((mul_eq_zero.mp ab).resolve_left ai),
      imag_axis hd ((mul_eq_zero.mp ad.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr ht.ne') ai))⟩
  have bi : b.im ≠ 0 := by
    intro e
    rw [e, mul_zero] at ab
    exact mul_ne_zero (mul_ne_zero ht.ne' ar) (unit_re_ne hb e) ab.symm
  have dr : d.re ≠ 0 := by
    intro e
    rw [e, mul_zero] at ad
    exact mul_ne_zero ar (unit_im_ne hd e) ad
  have br : b.re ≠ 0 := by
    intro e
    rw [e, mul_zero] at ab
    exact mul_ne_zero ai bi ab
  have di : d.im ≠ 0 := by
    intro e
    rw [e, mul_zero] at ad
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht.ne') ai) dr ad.symm
  let p := (a.im * b.im) * (a.re * d.im) * (b.re * d.re)
  have pn : p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ai bi) (mul_ne_zero ar di)) (mul_ne_zero br dr)
  have pp : p = -(t^3) * p := by
    conv => lhs; unfold p; rw [ab, ad, bd]
    unfold p
    ring
  have bad : 1 = -(t^3) := mul_right_cancel₀ pn ((one_mul p).trans pp)
  linarith [pow_pos ht 3]


theorem unit_star {z : ℂ} (h : normSq z = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, h, Complex.ofReal_one]

private theorem same_real {x y : ℂ} (hx : normSq x = 1) (hy : normSq y = 1) (hr : x.re = y.re) :
    x = y ∨ x = star y := by
  have sq : x.im^2 = y.im^2 := by
    have e := unit_coordinates hx
    rw [hr] at e
    linarith [unit_coordinates hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · exact Or.inl (Complex.ext hr h)
  · exact Or.inr (by rw [Complex.star_def]; exact Complex.ext hr h)

private theorem ratio_eq (t u v : ℂ) (ht : normSq t = 1) (hu : normSq u = 1)
    (hv : normSq v = 1) (e : u.re + (v * star t).re = 0) :
    u = -(v * star t) ∨ t = -(u * v) := by
  have hn : normSq (-(v * star t)) = 1 := by
    rw [normSq_neg, map_mul, Complex.star_def, normSq_conj, ht, hv, one_mul]
  have hr : u.re = (-(v * star t)).re := by rw [neg_re]; linarith
  rcases same_real hu hn hr with h | h
  · exact Or.inl h
  · right
    rw [h, star_neg, star_mul, star_star, neg_mul, neg_neg, mul_assoc, unit_star hv, mul_one]

/-- The three real autocorrelation equations for unit ratios imply the
negative product relation. The only parameter bound needed is X > 1. -/
theorem ratio_product (X : ℝ) (hX : 1 < X) (t u v : ℂ)
    (ht : normSq t = 1) (hu : normSq u = 1) (hv : normSq v = 1)
    (e₁ : X * t.re + (u * star v).re = 0)
    (e₂ : u.re + (v * star t).re = 0) (e₃ : v.re + (u * star t).re = 0) :
    t = -(u * v) := by
  rcases ratio_eq t u v ht hu hv e₂ with e | e
  · rcases ratio_eq t v u ht hv hu e₃ with f | f
    · have h : u * (1:ℂ) = u * (star t)^2 := by
        conv => lhs; rw [mul_one, e, f, neg_mul, neg_neg, mul_assoc, ← sq]
      have h₂ : (star t)^2 = (1:ℂ)^2 := by
        rw [one_pow]; exact (mul_left_cancel₀ (unit_ne hu) h).symm
      have n : normSq (u * star v) = 1 := by
        rw [map_mul, hu, Complex.star_def, normSq_conj, hv, one_mul]
      have bound : (u * star v).re ^ 2 ≤ 1 := by
        nlinarith [unit_coordinates n, sq_nonneg (u * star v).im]
      have q : t.re^2 = 1 := by
        have r := congrArg star h₂
        rw [star_pow, star_star, star_pow, star_one] at r
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with rfl | rfl <;> norm_num
      rw [eq_neg_of_add_eq_zero_right e₁, neg_sq, mul_pow, q, mul_one] at bound
      nlinarith
    · rwa [mul_comm u v]
  · exact e

/-- Cross products between the last three seeds force a quarter-turn
between the corresponding phases. The three pairs use the same identity. -/
theorem cross_square (a b c d : ℂ)
    (ha : normSq a = 1) (hb : normSq b = 1) (hd : normSq d = 1)
    (h : (star (-(a*b)) * c) * (star a * (-(c*d))) = -(star b * d)) :
    c^2 = -(a^2) := by
  have hn : star b * d ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (unit_ne hb)) (unit_ne hd)
  rw [star_neg, star_mul] at h
  apply mul_left_cancel₀ hn
  calc
    _ = (a * star a)^2 * ((star b * d) * c^2) := by
      rw [mul_comm a, unit_star ha, one_pow, one_mul]
    _ = a^2 * ((-(star b * star a) * c) * (star a * (-(c*d)))) := by ring
    _ = _ := by rw [h]; ring

end Sic4.Seed
