import Sic4.Character
import Mathlib.Tactic.Linarith

/-! Elementary incidence bounds for a complex four-dimensional SIC. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC)

/-- Squaring the estimate for one row of a three-vector dependence. -/
private theorem dep_bound {i j k : Label} (hij : i ≠ j) (hik : i ≠ k)
    (a b c : ℂ) (h : a • S.v i + b • S.v j + c • S.v k = 0) :
    5 * Complex.normSq a ≤ 2 * (Complex.normSq b + Complex.normSq c) := by
  have t := congrArg (fun x : Vec => star (S.v i) ⬝ᵥ x) h
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at t
  change a * overlap (S.v i) (S.v i) + b * overlap (S.v i) (S.v j) +
    c * overlap (S.v i) (S.v k) = 0 at t
  rw [S.unit i, mul_one, add_assoc] at t
  have hl := Complex.normSq_nonneg
    (b * overlap (S.v i) (S.v j) - c * overlap (S.v i) (S.v k))
  rw [eq_neg_of_add_eq_zero_left t, Complex.normSq_neg, Complex.normSq_add,
    Complex.normSq_mul, Complex.normSq_mul, S.angle i j hij, S.angle i k hik]
  rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
    S.angle i j hij, S.angle i k hik] at hl
  linarith

/-- Any three distinct lines of the configuration are linearly independent. -/
theorem independent_three (a : Fin 3 → Label) (ha : Function.Injective a) :
    LinearIndependent ℂ (S.v ∘ a) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Function.comp_apply,
    Fin.succ_zero_eq_one, ← add_assoc] at hc
  change c 0 • S.v (a 0) + c 1 • S.v (a 1) + c 2 • S.v (a 2) = 0 at hc
  have h01 : a 0 ≠ a 1 := ha.ne (by decide)
  have h12 : a 1 ≠ a 2 := ha.ne (by decide)
  have h20 : a 2 ≠ a 0 := ha.ne (by decide)
  have h0 := S.dep_bound h01 h20.symm (c 0) (c 1) (c 2) hc
  have h1 := S.dep_bound h12 h01.symm (c 1) (c 2) (c 0)
    (by rw [add_comm _ (c 0 • _), ← add_assoc]; exact hc)
  have h2 := S.dep_bound h20 h12.symm (c 2) (c 0) (c 1)
    (by rw [add_assoc, add_comm]; exact hc)
  have s0 := Complex.normSq_nonneg (c 0)
  have s1 := Complex.normSq_nonneg (c 1)
  have s2 := Complex.normSq_nonneg (c 2)
  apply Complex.normSq_eq_zero.mp
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> linarith


/-- Weighted second moment for a Hermitian test matrix. -/
theorem centered_moment (E : Mat) (hh : Eᴴ = E) (d s b : ℝ)
    (hd : E.trace = d) (hs : (E * E).trace = s) :
    (∑ i, (5 * (E * S.P i).trace.re - b)^2) =
      20*s + 20*d^2 - 40*b*d + 16*b^2 := by
  have real (i : Label) : ((E * S.P i).trace.re : ℂ) = (E * S.P i).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hh, P_hermitian,
        trace_mul_comm]
  have h : (∑ i, (5 * (E * S.P i).trace - (b : ℂ))^2) =
      20*(s : ℂ) + 20*(d : ℂ)^2 - 40*b*d + 16*(b : ℂ)^2 := by
    have second := S.second_moment E E
    have first := S.sum_tr E
    rw [hs, hd] at second
    rw [hd] at first
    have expand (u : ℂ) : (5*u - (b : ℂ))^2 =
        25*(u*u) - (10*b)*u + (b : ℂ)^2 := by ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Label,
      Fintype.card_fin]
    push_cast
    linear_combination 5 * second - 10 * (b : ℂ) * first
  apply Complex.ofReal_injective
  rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, map_sum]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_ofNat, real]
  exact h

theorem orthogonal_seven (t : Finset Label) (ht : 7 ≤ t.card) (x : Vec)
    (hx : ∀ i ∈ t, overlap x (S.v i) = 0) : x = 0 := by
  let E := vecMulVec x (star x)
  let d := E.trace.re
  have hx2 : star (star x) = x := by funext i; simp
  have hh : Eᴴ = E := by simp [E, hx2]
  have hd : E.trace = (d : ℂ) := by
    symm
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, hh]
  have hs : (E * E).trace = ((d^2 : ℝ) : ℂ) := by
    have dd : star x ⬝ᵥ x = (d : ℂ) := by
      rw [dotProduct_comm]
      exact hd
    rw [show E * E = (d : ℂ) • E by
        dsimp only [E]
        rw [vecMulVec_mul_vecMulVec, dd, vecMulVec_smul],
      trace_smul, smul_eq_mul, hd, Complex.ofReal_pow, sq]
  have hz (i : Label) (hi : i ∈ t) : (5 * (E * S.P i).trace.re - 2*d)^2 = 4*d^2 := by
    have h : star x ⬝ᵥ S.v i = 0 := hx i hi
    dsimp only [E, P]
    rw [vecMulVec_mul_vecMulVec, h, zero_smul, trace_vecMulVec, dotProduct_zero,
      Complex.zero_re]
    ring
  have bound : (t.card : ℝ) * (4*d^2) ≤ 20*d^2 + 20*d^2 - 40*(2*d)*d + 16*(2*d)^2 := by
    rw [← S.centered_moment E hh d (d^2) (2*d) hd hs]
    calc
      _ = ∑ i ∈ t, (5 * (E * S.P i).trace.re - 2*d)^2 := by
        rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hc : (7 : ℝ) ≤ t.card := by exact_mod_cast ht
  have h0 : d = 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg d)]
  have sum : (∑ j, Complex.normSq (x j)) = 0 := by
    apply Complex.ofReal_injective
    rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, map_sum]
    rw [h0, Complex.ofReal_zero] at hd
    simpa only [E, trace_vecMulVec, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.ofRealHom_eq_coe, Complex.ofReal_zero] using hd
  funext j
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp sum
      j (Finset.mem_univ _))


/-- The trace-square incidence bound. A projection of trace k contains
at most 4k/(5-k) labels. This also applies to spectral projections. -/
theorem projection_bound (E : Mat) (k : ℕ) (hh : Eᴴ = E) (he : E * E = E)
    (ht : E.trace = (k : ℂ)) (hk : k < 5) (t : Finset Label)
    (h : ∀ i ∈ t, E * S.P i = S.P i) : t.card * (5-k) ≤ 4*k := by
  have hd : E.trace = ((k : ℝ) : ℂ) := by simpa using ht
  have hs : (E*E).trace = ((k : ℝ) : ℂ) := by rw [he, hd]
  have sub : (t.card : ℝ) * (5 - k : ℝ)^2 ≤
      ∑ i, (5 * (E * S.P i).trace.re - (k : ℝ))^2 := by
    calc
      _ = ∑ i ∈ t, (5 * (E * S.P i).trace.re - (k : ℝ))^2 := by
        have hits (i : Label) (hi : i ∈ t) :
            (5 * (E * S.P i).trace.re - (k : ℝ))^2 = (5 - k : ℝ)^2 := by
          rw [h i hi, tr_P, Complex.one_re, mul_one]
        rw [Finset.sum_congr rfl hits, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  rw [S.centered_moment E hh k k k hd hs] at sub
  have hk' : (k : ℝ) < 5 := by exact_mod_cast hk
  have b : (t.card : ℝ) * (5 - k) ≤ 4 * (k : ℝ) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hk')
    linarith
  have ck : ((5 - k : ℕ) : ℝ) = 5 - (k : ℝ) := by rw [Nat.cast_sub hk.le]; norm_num
  rw [← ck] at b
  exact_mod_cast b

end Sic4.SIC
