import Sic4.TernaryCertChart

/-! Injectivity of the sixteen linear systems at the standard orbit. -/

namespace Sic4.Walsh
open Cert

variable {F : Type} [Field F] [CharP F 3] {x i : F}

private theorem certified_left (q : x ^ 4 = x ^ 2 + 1) (k s u : Site) :
    (∑ t, eval x (inverseCode k s t) * eval x (system k t u)) =
      if s = u then 1 else 0 := by
  have inv := congrArg (eval x) (inverse_product k s u)
  simpa only [product, eval_sum16, eval_times q, apply_ite (eval x), eval_one, eval_zero] using inv

/-- In a Fourier summand the tightness equation, skew symmetry and
the mean-zero gauge already imply that the tangent is zero. -/
theorem ternary_cert (hi : i ^ 2 = -1) (hx : x ^ 2 = 2 + i) (k : Site) (v : Site → F)
    (h : ∀ t, ∑ u, (modelChart x i 0 (weylLabel u) (weylLabel t) +
      phaseChar i k (t-u) * modelChart x i 0 (weylLabel (t-u)) (weylLabel t)) * v u = v t)
    (hs : ∀ t, v (-t) + phaseChar i k (-t) * v t = 0)
    (hz : ∑ t, v t = 0) : ∀ t, v t = 0 := by
  have q := quartic hi hx
  have van (t : Site) : ∑ u, eval x (system k t u) * v u = 0 := by
    simp only [system, eval_plus, eval_times q, chart_eval hi hx, eval_phase hi hx,
      apply_ite (eval x), eval_one, eval_zero, add_mul, one_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hz, add_zero]
    have ht := h t
    simp only [add_mul, Finset.sum_add_distrib] at ht
    rw [ht]
    simpa only [neg_neg] using hs (-t)
  intro s
  calc
    v s = ∑ u, (if s = u then (1:F) else 0) * v u := by simp
    _ = ∑ t, eval x (inverseCode k s t) * (∑ u, eval x (system k t u) * v u) := by
      simp only [← certified_left q k, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp only [van, mul_zero, Finset.sum_const_zero]

end Sic4.Walsh
