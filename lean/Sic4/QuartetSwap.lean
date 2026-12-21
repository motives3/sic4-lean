import Sic4.Basic
import Mathlib.Data.Real.Sqrt

/-! The two squared distances prohibited for phases of a positive quartet. -/

noncomputable section
namespace Sic4

private theorem forbidden (q x : ℂ) (hq : q ^ 2 = 5)
    (hd : (q - 1) ^ 2 = x * (4 - x) ∨ (3 + q - x) * x = 2 + 2 * q) :
    x ≠ 0 ∧ x ≠ 2 * q - 2 := by
  constructor
  · intro hx
    subst x
    rcases hd with hd | hd
    · have h : q = 3 := by linear_combination (hq - hd) / 2
      rw [h] at hq
      norm_num at hq
    · have h : q = -1 := by linear_combination -hd / 2
      rw [h] at hq
      norm_num at hq
  · intro hx
    subst x
    rcases hd with hd | hd
    · have h : q = 19/9 := by linear_combination (5 * hq - hd) / 18
      rw [h] at hq
      norm_num at hq
    · have h : q = 11/5 := by linear_combination (hd + 2 * hq) / 10
      rw [h] at hq
      norm_num at hq

/-- Sums a,b and products p,r of the two pairs. The real first moment and
reciprocity split the problem into p=1 and a=p*b. -/
private theorem two_pairs (a b p r s q x : ℂ) (hq : q ^ 2 = 5) (hs : s ^ 2 = 2 + 2 * q)
    (h1 : a + b = s) (h2 : a ^ 2 + b ^ 2 = 2 * (p + r))
    (h3 : p * b + r * a = s) (h4 : p * r = 1) (hx : a ^ 2 = p * x) :
    x ≠ 0 ∧ x ≠ 2 * q - 2 := by
  have he : a * b + p + r = 1 + q := by
    linear_combination ((a + b + s) * h1 + hs - h2) / 2
  have branch : (p - 1) * (p * b - a) = 0 := by
    linear_combination p * h3 - p * h1 - a * h4
  apply forbidden q x hq
  rcases mul_eq_zero.mp branch with ht | ht
  · left
    have pe := sub_eq_zero.mp ht
    subst p
    have re : r = 1 := by simpa using h4
    subst r
    have h : a * b = q - 1 := by linear_combination he
    have ha : a ^ 2 = x := by simpa using hx
    have hb : b ^ 2 = 4 - x := by linear_combination h2 - ha
    rw [← h, mul_pow, hb, ha]
  · right
    have ha : p * b = a := sub_eq_zero.mp ht
    have hb : r * a = b := by linear_combination b * h4 - r * ha
    have heq : x = a * b := by
      apply mul_left_cancel₀ (show p ≠ 0 by intro h; rw [h, zero_mul] at h4; exact zero_ne_one h4)
      linear_combination -hx - a * ha
    rw [heq]
    linear_combination -a * b * he + a * ha + b * hb + (a + b + s) * h1 + hs

private theorem pair_norm (u v : ℂ) (hu : u * star u = 1) (hv : v * star v = 1) :
    (u * v) * star (u + v) = u + v ∧
    (u + v) ^ 2 = u * v * (4 - (Complex.normSq (u - v) : ℂ)) := by
  rw [← Complex.mul_conj, ← Complex.star_def, star_add, star_sub]
  constructor
  · linear_combination v * hu + u * hv
  · linear_combination v * (u - v) * hu - u * (u - v) * hv

private theorem first_two (u v y z : ℂ) (s : ℝ)
    (hu : u * star u = 1) (hv : v * star v = 1) (hy : y * star y = 1)
    (hz : z * star z = 1) (h1 : u + v + y + z = s)
    (h2 : u ^ 2 + v ^ 2 + y ^ 2 + z ^ 2 = 0) (h4 : u * v * y * z = 1)
    (hr : s ^ 2 = 2 + 2 * Real.sqrt 5) :
    Complex.normSq (u - v) ≠ 4 ∧ Complex.normSq (u - v) ≠ 6 - 2 * Real.sqrt 5 := by
  have ab : (u + v) + (y + z) = s := by linear_combination h1
  have sq : (u + v) ^ 2 + (y + z) ^ 2 = 2 * (u * v + y * z) := by linear_combination h2
  have h : (u * v) * (y * z) = 1 := by linear_combination h4
  have a := (pair_norm u v hu hv).1
  have b := (pair_norm y z hy hz).1
  have hc : star (u + v) + star (y + z) = (s : ℂ) := by
    rw [← star_add, ab, Complex.star_def, Complex.conj_ofReal]
  have tr : (u * v) * (y + z) + (y * z) * (u + v) = s := by
    linear_combination (star (u + v) + star (y + z)) * h - (y * z) * a - (u * v) * b + hc
  have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs : (s : ℂ) ^ 2 = 2 + 2 * (Real.sqrt 5 : ℂ) := by exact_mod_cast hr
  have ht := two_pairs _ _ _ _ _ _ _ hq hs ab sq tr h (pair_norm u v hu hv).2
  constructor
  · intro he
    apply ht.1
    rw [he]
    norm_num
  · intro he
    apply ht.2
    rw [he]
    push_cast
    ring

theorem quartet_swap (t : Fin 4 → ℂ) (s : ℝ)
    (hu : ∀ i, Complex.normSq (t i) = 1)
    (hs : (∑ i, t i) = (s : ℂ)) (hs2 : (∑ i, t i ^ 2) = 0)
    (hp : (∏ i, t i) = 1) (hr : s ^ 2 = 2 + 2 * Real.sqrt 5) (i j : Fin 4) :
    Complex.normSq (t i - t j) ≠ 4 ∧ Complex.normSq (t i - t j) ≠ 6 - 2 * Real.sqrt 5 := by
  by_cases hij : i = j
  · subst j
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hn : (0 : ℝ) ≠ 6 - 2 * Real.sqrt 5 := by
      intro h
      have hq : Real.sqrt 5 = 3 := by linear_combination h / 2
      rw [hq] at hh
      norm_num at hh
    simp [hn]
  let τ := Equiv.swap (0 : Fin 4) i
  let ρ := (Equiv.swap 1 (τ.symm j)).trans τ
  have hne : 0 ≠ τ.symm j := by
    intro he
    have h := congrArg τ he
    rw [τ.apply_symm_apply] at h
    exact hij (by simpa [τ] using h)
  have h0 : ρ 0 = i := by
    rw [show ρ 0 = τ (Equiv.swap 1 (τ.symm j) 0) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by decide) hne]
    exact Equiv.swap_apply_left _ _
  have h1 : ρ 1 = j := by simp [ρ]
  have unit (k : Fin 4) : t k * star (t k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one]
  have sm := (Equiv.sum_comp ρ t).trans hs
  have sm2 := (Equiv.sum_comp ρ (fun k => t k ^ 2)).trans hs2
  have pr := (Equiv.prod_comp ρ t).trans hp
  rw [Fin.sum_univ_four, h0, h1] at sm sm2
  rw [Fin.prod_univ_four, h0, h1] at pr
  exact first_two _ _ _ _ _ (unit i) (unit j) (unit _) (unit _) sm sm2 pr hr

end Sic4
