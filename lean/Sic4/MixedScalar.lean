import Sic4.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The mixed real quartet. After the first entry is normalized to one,
the linear and quadratic measurement equations allow at most six tuples. The two exceptional tuples have a vanishing first pair sum. -/

noncomputable section
namespace Sic4

def mixedR : ℝ := (Real.sqrt 5 - 1)/2

def mixedI (a : Bool) : ℂ := if a then Complex.I else -Complex.I

def mixedRatio (a : Bool) : ℂ :=
  - (1 - (mixedR : ℂ) * mixedI a) / (1 + (mixedR : ℂ) * mixedI a)

def mixedExceptional (a : Bool) : Vec := ![1, -1, mixedI a, -mixedI a]

def mixedRegular (p : Bool × Bool) : Vec :=
  let z := mixedI p.1
  let y := mixedRatio p.1
  if p.2 then ![1, y, -z*y, z] else ![1, y, z, -z*y]

theorem mixedR_quad : mixedR^2 + mixedR = 1 := by
  unfold mixedR
  linear_combination Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0) / 4

theorem mixedR_pos : 0 < mixedR := by
  unfold mixedR
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)]

private theorem mixedI_flip (a : Bool) : mixedI (!a) = -mixedI a := by
  cases a <;> simp [mixedI]

private theorem mixedI_norm (a : Bool) (x : ℝ) :
    Complex.normSq (1 + (x:ℂ)*mixedI a) = 1 + x^2 := by
  cases a <;> simp [mixedI, Complex.normSq_apply] <;> ring

private theorem mixed_den (a : Bool) : 1 + (mixedR:ℂ)*mixedI a ≠ 0 := by
  intro h
  have hn := mixedI_norm a mixedR
  rw [h, map_zero] at hn
  nlinarith [sq_nonneg mixedR]

theorem mixedRatio_norm (a : Bool) :
    Complex.normSq (1 + mixedRatio a) = 4*mixedR^2/(1+mixedR^2) := by
  have e := (eq_div_iff (mixed_den a)).mp (show mixedRatio a = _ from rfl)
  have f : (1 + mixedRatio a) * (1 + (mixedR:ℂ) * mixedI a) =
      2 * (mixedR:ℂ) * mixedI a := by linear_combination e
  have n : Complex.normSq (mixedI a) = 1 := by cases a <;> simp [mixedI]
  apply (eq_div_iff (by nlinarith [sq_nonneg mixedR] : 1+mixedR^2 ≠ 0)).mpr
  rw [← mixedI_norm a, ← map_mul, f, map_mul, map_mul, n, Complex.normSq_ofReal]
  norm_num
  ring

theorem mixedRegular_norm (p : Bool × Bool) :
    Complex.normSq (1 + mixedRegular p 1) = 4*mixedR^2/(1+mixedR^2) := by
  rcases p with ⟨a, _ | _⟩ <;> exact mixedRatio_norm a

theorem mixedExceptional_norm (a : Bool) :
    Complex.normSq (1 + mixedExceptional a 1) = 0 := by
  change Complex.normSq (1 + -1) = 0
  simp

/-- If four unit complex numbers 1,x,y,z sum to zero, one of x,y,z
is -1. This follows by multiplying the conjugated sum by xyz. -/
private theorem antipodes {x y z : ℂ}
    (hx : x * star x = 1) (hy : y * star y = 1) (hz : z * star z = 1)
    (hs : 1 + x + y + z = 0) : x = -1 ∨ y = -1 ∨ z = -1 := by
  have conj := congrArg star hs
  rw [star_add, star_add, star_add, star_one, star_zero] at conj
  have h : (x+1)*((y+1)*(z+1)) = 0 := by
    linear_combination hs + x*y*z*conj - y*z*hx - x*z*hy - x*y*hz
  simpa only [mul_eq_zero, add_eq_zero_iff_eq_neg] using h

private theorem phase_pair {x y : ℂ} (h : x^2 = -y^2) :
    ∃ a : Bool, x = mixedI a * y := by
  have sq : x^2 = (Complex.I * y)^2 := by rw [mul_pow, Complex.I_sq, neg_one_mul, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with hp | hm
  · exact ⟨true, hp⟩
  · exact ⟨false, by simp only [mixedI, Bool.false_eq_true, if_false, neg_mul]; exact hm⟩

private theorem no_first_pair {y z w : ℂ}
    (hz : Complex.normSq z = 1) (ys : y^2 = -1) (ws : w^2 = -z^2)
    (hr : 1+y = (mixedR:ℂ)*(z+w)) : False := by
  obtain ⟨a, ha⟩ := phase_pair (x := y) (y := 1) (by rw [ys, one_pow])
  obtain ⟨b, hb⟩ := phase_pair ws
  have m (a : Bool) : Complex.normSq (1 + mixedI a) = 2 := by
    simpa [one_add_one_eq_two] using mixedI_norm a 1
  have nw : Complex.normSq (z+w) = 2 := by
    rw [hb, ← one_add_mul, map_mul, m, hz, mul_one]
  rw [ha, mul_one] at hr
  have e := congrArg Complex.normSq hr
  rw [m, map_mul, nw, Complex.normSq_ofReal] at e
  nlinarith [mixedR_pos, mixedR_quad]

private theorem pair_shapes (y z w : ℂ) (zs : z^2 = -1) (ws : w^2 = -y^2)
    (hr : 1+y = (mixedR:ℂ)*(z+w)) :
    (∃ a : Bool, y = -1 ∧ z = mixedI a ∧ w = -mixedI a) ∨
    (∃ a : Bool, y = mixedRatio a ∧ z = mixedI a ∧ w = -mixedI a * y) := by
  obtain ⟨a, ha⟩ := phase_pair (x := z) (y := 1) (by rw [zs, one_pow])
  obtain ⟨b, hb⟩ := phase_pair ws
  rw [mul_one] at ha
  rw [ha, hb] at hr
  by_cases e : b = a
  · subst b
    have d : 1 - (mixedR:ℂ)*mixedI a ≠ 0 := by
      simpa only [mixedI_flip, mul_neg, ← sub_eq_add_neg] using mixed_den (!a)
    have h : (1-(mixedR:ℂ)*mixedI a)*(y+1) = 0 := by linear_combination hr
    have y' := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left d)
    exact Or.inl ⟨a, y', ha, by rw [hb, y', mul_neg_one]⟩
  · have e' : b = !a := by cases a <;> cases b <;> simp_all
    rw [e', mixedI_flip] at hr hb
    right
    refine ⟨a, ?_, ha, hb⟩
    unfold mixedRatio
    apply (eq_div_iff (mixed_den a)).mpr
    linear_combination hr


theorem mixed_classification (t : Vec) (h0 : t 0 = 1) (hu : ∀ i, Complex.normSq (t i) = 1)
    (h2 : ∑ i, t i ^ 2 = 0) (hr : 1 + t 1 = (mixedR : ℂ) * (t 2 + t 3)) :
    ((∃ ε : Bool, t = mixedExceptional ε) ∧ Complex.normSq (1 + t 1) = 0) ∨
    ((∃ p : Bool × Bool, t = mixedRegular p) ∧
      Complex.normSq (1 + t 1) = 4*mixedR^2/(1+mixedR^2)) := by
  have sq (i : Fin 4) : t i ^ 2 * star (t i ^ 2) = 1 := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.mul_conj, hu i,
      Complex.ofReal_one, one_pow]
  have sum : 1 + t 1^2 + t 2^2 + t 3^2 = 0 := by
    simp [Fin.sum_univ_succ, h0] at h2
    linear_combination h2
  suffices cases' : (∃ ε : Bool, t = mixedExceptional ε) ∨
      (∃ p : Bool × Bool, t = mixedRegular p) by
    rcases cases' with ⟨a, e⟩ | ⟨p, e⟩
    · exact Or.inl ⟨⟨a, e⟩, e.symm ▸ mixedExceptional_norm a⟩
    · exact Or.inr ⟨⟨p, e⟩, e.symm ▸ mixedRegular_norm p⟩
  rcases antipodes (sq 1) (sq 2) (sq 3) sum with y | z | w
  · exact (no_first_pair (hu 2) y (by linear_combination sum - y) hr).elim
  · rcases pair_shapes _ _ _ z (by linear_combination sum - z) hr with
      ⟨a, h1, h2', h3⟩ | ⟨a, h1, h2', h3⟩
    · left
      refine ⟨a, ?_⟩
      funext i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2' | exact h3
    · right
      refine ⟨(a,false), ?_⟩
      rw [h1] at h3
      funext i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2' | exact h3
  · rw [add_comm (t 2)] at hr
    rcases pair_shapes _ _ _ w (by linear_combination sum - w) hr with
      ⟨a, h1, h3, h2'⟩ | ⟨a, h1, h3, h2'⟩
    · left
      refine ⟨!a, ?_⟩
      unfold mixedExceptional
      rw [mixedI_flip, neg_neg]
      funext i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2' | exact h3
    · right
      refine ⟨(a,true), ?_⟩
      rw [h1] at h2'
      funext i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2' | exact h3

end Sic4
