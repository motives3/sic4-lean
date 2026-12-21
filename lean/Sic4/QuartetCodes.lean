import Sic4.QuartetFrame

/-! Canonical phases for the twelve non-anchor rays. -/

noncomputable section
namespace Sic4.Quartet
open Matrix Finset
open scoped Matrix

variable {S : SIC} (Q : Quartet S)

def gauge (x : Label) : ℂ :=
  if x ∈ Q.rest then star (∑ i, (Q.M *ᵥ S.v x) i) / s else 1

def rep (x : Label) : Vec := Q.gauge x • S.v x

def code (x : Label) : Vec := Q.M *ᵥ Q.rep x

theorem gauge_unit (x : Label) : Complex.normSq (Q.gauge x) = 1 := by
  unfold gauge
  split
  · rename_i h
    rw [Complex.normSq_div, Complex.star_def, Complex.normSq_conj, Q.abs_sum x h,
      Complex.normSq_ofReal, ← sq, div_self (pow_ne_zero _ s_ne)]
  · exact map_one _

theorem code_apply (x : Label) (i : Fin 4) :
    Q.code x i = Q.gauge x * (q * overlap (S.v (Q.b i)) (S.v x)) := by
  rw [code, rep, mulVec_smul, Pi.smul_apply, smul_eq_mul, measure]

theorem code_anchor (i j : Fin 4) :
    Q.code (Q.b i) j = if j=i then q else 1 := by
  have hn : Q.b i ∉ Q.rest := by rw [Q.mem_rest]; exact fun h => h i rfl
  rw [code_apply, gauge, if_neg hn, one_mul]
  split
  · rename_i h; rw [h, S.unit, mul_one]
  · rename_i h
    rw [Q.gram j i h]
    change q * (q/5) = 1
    linear_combination qsq / 5

theorem code_unit (x : Label) (hx : x ∈ Q.rest) (i : Fin 4) :
    Complex.normSq (Q.code x i) = 1 := by
  rw [code, rep, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, gauge_unit,
    Q.unit_entry x hx i, one_mul]

theorem code_sum (x : Label) (hx : x ∈ Q.rest) : (∑ i, Q.code x i) = (s:ℂ) := by
  simp only [code, rep, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast s_ne
  rw [gauge, if_pos hx, div_mul_eq_mul_div, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Q.abs_sum x hx, Complex.ofReal_pow, sq,
    mul_div_cancel_right₀ _ hs]

theorem rep_overlap (x y : Label) :
    overlap (Q.rep x) (Q.rep y) = star (Q.gauge x) * Q.gauge y * overlap (S.v x) (S.v y) := by
  have h : star (Q.gauge x • S.v x) = star (Q.gauge x) • star (S.v x) := by
    funext j; simp
  rw [rep, rep, overlap, h, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, overlap, mul_assoc]

theorem rep_pair (x y : Label) (hne : x ≠ y) :
    Complex.normSq (overlap (Q.rep x) (Q.rep y)) = 1/5 := by
  rw [rep_overlap, map_mul, map_mul, Complex.star_def, Complex.normSq_conj, gauge_unit,
    gauge_unit, S.angle _ _ hne, one_mul, one_mul]

theorem rep_unit (x : Label) : overlap (Q.rep x) (Q.rep x) = 1 := by
  rw [rep_overlap, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, gauge_unit,
    Complex.ofReal_one, S.unit, one_mul]

theorem rep_code (x y : Label) : (5-q) * overlap (Q.rep x) (Q.rep y) =
    overlap (Q.code x) (Q.code y) - r * star (∑ i, Q.code x i) * (∑ i, Q.code y i) :=
  Q.reconstruct _ _

theorem code_inj : Function.Injective Q.code := by
  intro x y he
  have h := Q.rep_code x y
  rw [he, ← Q.rep_code y y, Q.rep_unit] at h
  by_contra hn
  have bad := Q.rep_pair x y hn
  rw [mul_left_cancel₀ c_ne h, map_one] at bad
  norm_num at bad

private theorem swap_overlap (u : Vec) (i j : Fin 4) (hne : i ≠ j) :
    overlap u (fun k => u (Equiv.swap i j k)) =
    overlap u u - Complex.normSq (u i - u j) := by
  have step (k : Fin 4) :
      star (u k) * u (Equiv.swap i j k) = star (u k) * u k -
      (if k=i then star (u i)*(u i-u j) else 0) -
      (if k=j then star (u j)*(u j-u i) else 0) := by
    by_cases h : k=i
    · subst k; rw [Equiv.swap_apply_left, if_pos rfl, if_neg hne]; ring
    by_cases g : k=j
    · subst k; rw [Equiv.swap_apply_right, if_pos rfl, if_neg h]; ring
    rw [Equiv.swap_apply_of_ne_of_ne h g, if_neg h, if_neg g]; ring
  simp only [overlap, dotProduct, Pi.star_apply, step, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true]
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_sub]
  ring

theorem swap_distance (x y : Label) (hne : x ≠ y)
    (i j : Fin 4) (hij : i ≠ j) (he : ∀ k, Q.code y k = Q.code x (Equiv.swap i j k)) :
    Complex.normSq (Q.code x i - Q.code x j) = 4 ∨
    Complex.normSq (Q.code x i - Q.code x j) = 6 - 2*Real.sqrt 5 := by
  have h := Q.rep_code x y
  rw [funext he, swap_overlap (Q.code x) i j hij, Equiv.sum_comp, sub_right_comm,
    ← Q.rep_code x x, Q.rep_unit, mul_one] at h
  have z := congrArg Complex.normSq h
  let D := Complex.normSq (Q.code x i - Q.code x j)
  rw [map_mul, Q.rep_pair x y hne, q,
    show (5:ℂ) - (Real.sqrt 5 : ℂ) = ((5 - Real.sqrt 5 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sub, Complex.normSq_ofReal, Complex.normSq_ofReal] at z
  have p : (D - 4)*(D - (6-2*Real.sqrt 5)) = 0 := by
    dsimp [D]
    linear_combination -z - 4/5 * Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  exact (mul_eq_zero.mp p).imp sub_eq_zero.mp sub_eq_zero.mp

end Sic4.Quartet
