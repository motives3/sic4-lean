import Sic4.MarkedEnergy
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-! The scalar endpoint for the upper compression estimate.
The matrix comparison is a hypothesis throughout this module. -/

noncomputable section
namespace Sic4.Upper

def h (x : ℝ) : ℝ := 4*x^4 - 20*x^3 + 53*x^2 - 22*x + 1

theorem h_strictAnti : StrictAntiOn h (Set.Icc 0 (1/16)) := by
  intro x hx y hy hxy
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  have ha : 0 < 22 - 53*(x+y) := by linarith
  have hb : 0 < 20 - 4*(x+y) := by linarith
  apply sub_pos.mp
  rw [show h x - h y =
    (y-x)*(22 - 53*(x+y) + (20 - 4*(x+y))*(x^2 + y^2) + 20*x*y) by unfold h; ring]
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

theorem h_sign : 0 < h (51/1000) ∧ h (52/1000) < 0 := by norm_num [h]

theorem root_exists_unique :
    ∃! x : ℝ, x ∈ Set.Ioo (51/1000) (52/1000) ∧ h x = 0 := by
  have hc : Continuous h := by
    unfold h
    exact (((((continuous_const.mul (continuous_id.pow 4)).sub
      (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul continuous_id)).add continuous_const)
  obtain ⟨x, ⟨lx, ux⟩, ex⟩ :=
    intermediate_value_Icc' (by norm_num : (51/1000:ℝ) ≤ 52/1000) hc.continuousOn
      (show 0 ∈ Set.Icc (h (52/1000)) (h (51/1000)) from ⟨h_sign.2.le,h_sign.1.le⟩)
  refine ⟨x, ⟨⟨lx.lt_of_ne ?_, ux.lt_of_ne ?_⟩, ex⟩, ?_⟩
  · intro e
    rw [← e] at ex
    exact h_sign.1.ne ex.symm
  · intro e
    rw [e] at ex
    exact h_sign.2.ne ex
  · rintro y ⟨⟨ly,uy⟩,ey⟩
    exact h_strictAnti.injOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (ey.trans ex.symm)

/-- The root isolated between 0.051 and 0.052. -/
def x₀ : ℝ := Classical.choose root_exists_unique.exists

theorem x₀_spec : x₀ ∈ Set.Ioo (51/1000) (52/1000) ∧ h x₀ = 0 :=
  Classical.choose_spec root_exists_unique.exists

def quadratic (x a : ℝ) : ℝ := -16*x*a^2 + (8*x^2 - 20*x + 4)*a + 6*x - 3

theorem endpoint (x : ℝ) (hx : 0 ≤ x) (hall : ∀ a : ℝ, 1 < a → quadratic x a ≤ 0) :
    x₀ ≤ x := by
  by_contra! hlt
  obtain ⟨⟨lo,up⟩,hr⟩ := x₀_spec
  have hu : x ≤ 1/16 := by linarith
  have hp := h_strictAnti (show x ∈ Set.Icc 0 (1/16) from ⟨hx,hu⟩)
    (show x₀ ∈ Set.Icc 0 (1/16) from ⟨by linarith,by linarith⟩) hlt
  have hx' : 0 < x := by
    rcases hx.eq_or_lt with e|e
    · have hq := hall 2 (by norm_num)
      norm_num [quadratic, ← e] at hq
    · exact e
  let a := (2*x^2 - 5*x + 1)/(8*x)
  have he : a*(8*x) = 2*x^2 - 5*x + 1 := div_mul_cancel₀ _ (by positivity)
  have ha : 1 < a := by
    apply (lt_div_iff₀ (by positivity : 0 < 8*x)).2
    nlinarith
  have hq : h x = 4*x * quadratic x a + (a*(8*x) - (2*x^2 - 5*x + 1))^2 := by
    unfold h quadratic
    ring
  rw [he, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at hq
  rw [hr, hq] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hall a ha))


/-- The trace and the discriminant of a principal-angle block. -/
def t (a x : ℝ) : ℝ := (a-1)/2 + (a/2+1/4)*x
def k (a x : ℝ) : ℝ := t a x ^ 2 + a*x*(3-x)/2
def f (a x : ℝ) : ℝ := (t a x + Real.sqrt (k a x))/2

private theorem k_pos (a x : ℝ) (ha : 1 < a) (hx : 0 ≤ x) : 0 < k a x := by
  have hb : 0 < 2*a^2 + 5*a - 1 := by nlinarith
  rw [show k a x = (2*a-1)^2/16*x^2 + (2*a^2 + 5*a - 1)/4*x + (a-1)^2/4 by
    unfold k t
    ring]
  have hc : 0 < a-1 := by linarith
  positivity

private def tangent (a m x : ℝ) : ℝ :=
  (2*a-1)^2/8*m*x + (2*a^2 + 5*a - 1)/4*(m+x) + (a-1)^2/2

/-- Supporting line for the radical, multiplied by twice the radical at the mean. -/
private theorem sqrt_support (a m x : ℝ) (ha : 1 < a) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    2 * Real.sqrt (k a m) * Real.sqrt (k a x) ≤ tangent a m x := by
  have hp : 0 ≤ tangent a m x := by
    have hb : 0 < 2*a^2 + 5*a - 1 := by nlinarith
    unfold tangent
    positivity
  have hd : (2 * Real.sqrt (k a m) * Real.sqrt (k a x))^2 +
      a * (2*a+1) * (4*a-1)/4 * (x-m)^2 = tangent a m x ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (k_pos a m ha hm).le, Real.sq_sqrt (k_pos a x ha hx).le]
    unfold tangent k t
    ring
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < 4*a-1 := by linarith
  have hr : 0 ≤ a * (2*a+1) * (4*a-1)/4 * (x-m)^2 := by positivity
  exact le_of_sq_le_sq (by linarith only [hd, hr]) hp

/-- Algebraic three-point Jensen inequality for the positive eigenvalues. -/
theorem jensen (a x y z : ℝ) (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    f a x + f a y + f a z ≤ 3 * f a ((x+y+z)/3) := by
  let m := (x+y+z)/3
  have hm : 0 ≤ m := by unfold m; positivity
  have ht : tangent a m x + tangent a m y + tangent a m z = 6 * k a m := by
    unfold tangent m k t
    ring
  have hs : Real.sqrt (k a x) + Real.sqrt (k a y) + Real.sqrt (k a z) ≤
      3 * Real.sqrt (k a m) := by
    have hp := Real.sqrt_pos.mpr (k_pos a m ha hm)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt (k a m) by positivity)
    linarith only [sqrt_support a m x ha hm hx, sqrt_support a m y ha hm hy,
      sqrt_support a m z ha hm hz, ht, Real.sq_sqrt (k_pos a m ha hm).le]
  have hl : t a x + t a y + t a z = 3 * t a m := by unfold m t; ring
  change _ ≤ 3 * f a m
  unfold f
  linarith only [hs, hl]

theorem quadratic_of_comparison (a x y z : ℝ) (ha : 1 < a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : x+y+z ≤ 3)
    (hc : 3/8*(4*a-3) ≤ f a x + f a y + f a z) :
    quadratic ((x+y+z)/3) a ≤ 0 := by
  let m := (x+y+z)/3
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : m ≤ 1 := by unfold m; linarith
  have hj : f a x + f a y + f a z ≤ 3 * f a m := jensen a x y z ha hx hy hz
  have hq : (4*a-3)/4 - t a m ≤ Real.sqrt (k a m) := by
    unfold f at hj hc
    linarith only [hj,hc]
  have hq' : -Real.sqrt (k a m) ≤ (4*a-3)/4 - t a m := by
    have ht : t a m ≤ Real.sqrt (k a m) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (k_pos a m ha hm).le]
      have hp : 0 < a := by linarith
      have hh : 0 < 3-m := by linarith
      unfold k
      exact le_add_of_nonneg_right (by positivity)
    linarith
  have hh : ((4*a-3)/4 - t a m)^2 ≤ Real.sqrt (k a m)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')]
  rw [Real.sq_sqrt (k_pos a m ha hm).le] at hh
  change quadratic m a ≤ 0
  rw [show quadratic m a = 16*(((4*a-3)/4 - t a m)^2 - k a m) by
    unfold quadratic k t
    ring]
  linarith only [hh]

end Sic4.Upper

namespace Sic4.SIC
open Upper

/-- The upper bound assuming the scalar compression inequality (3) for all weights. -/
theorem J_upper_of_quadratic (S : SIC) (a : Label)
    (hall : ∀ b : ℝ, 1 < b → quadratic ((3 - S.angleTrace a)/3) b ≤ 0) :
    S.J a ≤ (30 - 96*x₀)*Real.sqrt 5 := by
  have he := endpoint _ (by linarith [(S.angleTrace_range a).2]) hall
  rw [S.J_trace, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)


/-- It suffices to prove the weighted comparison on the three principal-angle blocks. -/
theorem J_upper_of_pair_compression (S : SIC) (a : Label) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 3 - S.angleTrace a)
    (hc : ∀ b : ℝ, 1 < b → 3/8*(4*b-3) ≤ f b x + f b y + f b z) :
    S.J a ≤ (30 - 96*x₀)*Real.sqrt 5 := by
  apply S.J_upper_of_quadratic a
  intro b hb
  rw [← hs]
  exact quadratic_of_comparison b x y z hb hx hy hz
    (by linarith [(S.angleTrace_range a).1]) (hc b hb)

end Sic4.SIC
