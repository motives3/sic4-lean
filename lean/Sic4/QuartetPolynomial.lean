import Sic4.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! The quartic of normalized measurements against a positive real quartet.
The permutation argument counts multiplicities and permits repeated roots. -/

noncomputable section
namespace Sic4
open Polynomial Finset

set_option maxHeartbeats 650000 in
private theorem factorFour (a b c d s X : ℂ)
    (hs : s ≠ 0) (rs : star s = s)
    (h1 : a + (b + (c + d)) = s) (h2 : a^2 + (b^2 + (c^2 + d^2)) = 0)
    (ha : a * star a = 1) (hb : b * star b = 1)
    (hc : c * star c = 1) (hd : d * star d = 1) :
    (X-a)*((X-b)*((X-c)*(X-d))) = X^4 - s*X^3 + s^2/2*X^2 - s*X + 1 := by
  let m := a*b+a*c+a*d+b*c+b*d+c*d
  let n := a*b*c+a*b*d+a*c*d+b*c*d
  let k := a*b*c*d
  have E2 : m = s^2/2 := by
    unfold m
    linear_combination ((a+b+c+d+s)*h1-h2)/2
  have mirror : k * star m = m := by
    unfold k m
    simp only [star_add, star_mul]
    linear_combination
      b*c*d*(star b+star c+star d)*ha +
      (c*d+a*c*d*(star c+star d))*hb + (b*d+a*d+a*b*d*star d)*hc + (b*c+a*c+a*b)*hd
  have real : star m = m := by
    rw [E2, star_div₀, star_pow, rs, star_ofNat]
  have mn : m ≠ 0 := by rw [E2]; exact div_ne_zero (pow_ne_zero _ hs) (by norm_num)
  have E4 : k = 1 := by
    rw [real] at mirror
    exact mul_right_cancel₀ mn (mirror.trans (one_mul m).symm)
  have E3 : n = s := by
    have r := congrArg star h1
    rw [star_add, star_add, star_add, rs] at r
    have eq : k * (star a + (star b + (star c + star d))) = n := by
      unfold k n
      linear_combination b*c*d*ha + a*c*d*hb + a*b*d*hc + a*b*c*hd
    rw [E4, one_mul, r] at eq
    exact eq.symm
  unfold k at E4
  unfold n at E3
  unfold m at E2
  linear_combination -X^3*h1 + X^2*E2 - X*E3 + E4

theorem quartet_polynomial (t : Fin 4 → ℂ) (s : ℝ) (hs : s ≠ 0)
    (h1 : ∑ i, t i = (s:ℂ)) (h2 : ∑ i, t i^2 = 0)
    (hu : ∀ i, Complex.normSq (t i) = 1) (X : ℂ) :
    (∏ i, (X - t i)) = X^4 - s*X^3 + (s:ℂ)^2/2*X^2 - s*X + 1 := by
  have u (i : Fin 4) : t i * star (t i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu i, Complex.ofReal_one]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ] at h1 h2 ⊢
  exact factorFour _ _ _ _ _ X (by exact_mod_cast hs) (by simp) h1 h2
    (u 0) (u 1) (u 2) (u 3)

theorem quartet_prod_one (t : Fin 4 → ℂ) (s : ℝ) (hs : s ≠ 0)
    (h1 : ∑ i, t i = (s:ℂ)) (h2 : ∑ i, t i^2 = 0)
    (hu : ∀ i, Complex.normSq (t i) = 1) : (∏ i, t i) = 1 := by
  have eq := quartet_polynomial t s hs h1 h2 hu 0
  simpa [Fin.prod_univ_succ] using eq

/-- Agreement of all evaluations gives equality of the multisets of roots.
Matching the indices over each value recovers a permutation. -/
theorem perm_of_product_eq {ι : Type} [Fintype ι] (t u : ι → ℂ)
    (h : ∀ x : ℂ, (∏ i, (x - t i)) = ∏ i, (x - u i)) :
    ∃ e : Equiv.Perm ι, ∀ i, t i = u (e i) := by
  classical
  letI : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
  have eq : (∏ i, (X - C (t i))) = ∏ i, (X - C (u i)) := by
    apply Polynomial.funext
    intro x
    simp only [eval_prod, eval_sub, eval_X, eval_C, h]
  have roots (v : ι → ℂ) : (∏ i, (X - C (v i))).roots = (univ : Finset ι).val.map v := by
    simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C ((univ : Finset ι).val.map v)
  have m := (roots t).symm.trans ((congrArg Polynomial.roots eq).trans (roots u))
  have card (x : ℂ) : Fintype.card {i // t i = x} = Fintype.card {i // u i = x} := by
    have hc := congrArg (Multiset.count x) m
    rw [Multiset.count_map, Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [← Finset.filter_val, eq_comm (a := x), Finset.card] using hc
  let e (x : ℂ) : {i // t i = x} ≃ {i // u i = x} := Fintype.equivOfCardEq (card x)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem quartet_perm (t u : Fin 4 → ℂ) (s : ℝ) (hs : s ≠ 0)
    (h1 : ∑ i, t i = (s:ℂ)) (h2 : ∑ i, t i^2 = 0) (hu : ∀ i, Complex.normSq (t i) = 1)
    (h1' : ∑ i, u i = (s:ℂ)) (h2' : ∑ i, u i^2 = 0) (hu' : ∀ i, Complex.normSq (u i) = 1) :
    ∃ e : Equiv.Perm (Fin 4), ∀ i, t i = u (e i) :=
  perm_of_product_eq t u fun x =>
    (quartet_polynomial t s hs h1 h2 hu x).trans (quartet_polynomial u s hs h1' h2' hu' x).symm

end Sic4
