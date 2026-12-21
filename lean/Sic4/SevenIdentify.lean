import Sic4.SixResidual
import Mathlib.Tactic.Linarith

/-! The third scalar moment identifies the missing projectors. -/
noncomputable section
namespace Sic4.Seven
open Finset Matrix

private theorem common_sums (S T : SIC) (F : Mat → ℂ) :
    (∑ i ∈ S.common T, F (S.P i)) = ∑ j ∈ T.common S, F (T.P j) := by
  choose g hg using fun i hi => (S.mem_common T i).mp hi
  refine Finset.sum_bij g ?_ ?_ ?_ ?_
  · intro i hi
    exact (T.mem_common S _).mpr ⟨i, (hg i hi).symm⟩
  · intro i hi j hj eq
    exact S.independent.injective ((hg i hi).trans ((congrArg T.P eq).trans (hg j hj).symm))
  · intro j hj
    obtain ⟨i, e⟩ := (T.mem_common S j).mp hj
    have hi := (S.mem_common T i).mpr ⟨j, e.symm⟩
    exact ⟨i, hi, T.independent.injective ((hg i hi).symm.trans e.symm)⟩
  · intro i hi
    exact congrArg F (hg i hi)

private theorem pair (S T : SIC) (k i : Label) :
    (S.P k * T.P i).trace = (Complex.normSq (overlap (S.v k) (T.v i)) : ℂ) := by
  rw [SIC.P, SIC.P, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (S.v k), star_dotProduct (T.v i) (S.v k),
      Complex.star_def, Complex.mul_conj]
  rfl

private theorem powers (S T : SIC) (k : Label)
    (e : (∑ i, (S.P k * S.P i).trace ^ 3) = ∑ i, (S.P k * T.P i).trace ^ 3)
    (c : Label → ℝ)
    (hc : ∀ i, (c i : ℂ) = (5 * (S.P k * T.P i).trace - 1) / 4) :
    (∑ i, c i ^ 2) = 1 ∧ (∑ i, c i ^ 3) = 1 := by
  let f (z : ℂ) := (5 * z - 1) / 4
  have one : (∑ i, (S.P k * S.P i).trace) = ∑ i, (S.P k * T.P i).trace :=
    (S.sum_tr _).trans (T.sum_tr _).symm
  have two : (∑ i, (S.P k * S.P i).trace ^ 2) = ∑ i, (S.P k * T.P i).trace ^ 2 := by
    apply mul_left_cancel₀ (show (5:ℂ) ≠ 0 by norm_num)
    simp only [sq, SIC.second_moment]
  have caseS (i) : f (S.P k * S.P i).trace = if k=i then 1 else 0 := by
    rw [S.tr_pair]
    split <;> norm_num [f]
  have fsq (z : ℂ) : f z ^ 2 = 25/16 * z^2 - 5/8 * z + 1/16 := by
    dsimp only [f]
    ring
  have fcu (z : ℂ) : f z ^ 3 = 125/64 * z^3 - 75/64 * z^2 + 15/64 * z - 1/64 := by
    dsimp only [f]
    ring
  have rep (i) : (c i : ℂ) = f (S.P k * T.P i).trace := hc i
  constructor
  · apply Complex.ofReal_injective
    push_cast
    rw [show ∀ h : Label → ℝ, ((∑ i, h i : ℝ) : ℂ) = ∑ i, (h i : ℂ) from
      fun h => map_sum Complex.ofRealHom h univ]
    simp only [Complex.ofReal_pow, rep]
    trans ∑ i, f (S.P k * S.P i).trace ^ 2
    · simp only [fsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, one, two]
    · simp [caseS, ite_pow]
  · apply Complex.ofReal_injective
    push_cast
    rw [show ∀ h : Label → ℝ, ((∑ i, h i : ℝ) : ℂ) = ∑ i, (h i : ℂ) from
      fun h => map_sum Complex.ofRealHom h univ]
    simp only [Complex.ofReal_pow, rep]
    trans ∑ i, f (S.P k * S.P i).trace ^ 3
    · simp only [fcu, sum_add_distrib, sum_sub_distrib, ← mul_sum, one, two, e]
    · simp [caseS, ite_pow]

private theorem unique_one (c : Label → ℝ) (sqsum : (∑ i, c i^2) = 1)
    (cusum : (∑ i, c i^3) = 1) :
    ∃ j, c j = 1 ∧ ∀ i, i ≠ j → c i = 0 := by
  have nonneg (i) (_ : i ∈ (univ : Finset Label)) : 0 ≤ c i ^ 2 := sq_nonneg _
  have gap (i) (_ : i ∈ (univ : Finset Label)) : 0 ≤ c i ^ 2 - c i ^ 3 := by
    have le : c i ^ 2 ≤ 1 := (single_le_sum nonneg (mem_univ i)).trans_eq sqsum
    have sub : 0 ≤ 1 - c i := by nlinarith [sq_nonneg (c i - 1)]
    nlinarith [mul_nonneg (sq_nonneg (c i)) sub]
  have each (i) : c i ^ 2 - c i ^ 3 = 0 :=
    (sum_eq_zero_iff_of_nonneg gap).mp (by rw [sum_sub_distrib, sqsum, cusum, sub_self]) i
      (mem_univ _)
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (sqsum.trans_ne one_ne_zero)
  have cj : c j = 1 := by
    apply mul_left_cancel₀ hj
    linear_combination -(each j)
  refine ⟨j,cj,?_⟩
  intro i h
  have rest : (∑ k ∈ univ.erase j, c k ^ 2) = 0 := by
    rw [← add_sum_erase univ _ (mem_univ j), cj, one_pow] at sqsum
    exact add_left_cancel (sqsum.trans (add_zero _).symm)
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (c k))).mp rest i (by simp [h]))

theorem identify (S T : SIC)
    (e : ∀ z : Vec, (∑ i ∈ (S.common T)ᶜ, (overlap z (S.v i))^3 *
      star ((overlap z (S.v i))^3)) =
      ∑ i ∈ (T.common S)ᶜ, (overlap z (T.v i))^3 * star ((overlap z (T.v i))^3)) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := by
  have existsLabel (k : Label) : ∃ j, S.P k = T.P j := by
    have pair_cube (X : SIC) (i : Label) : (S.P k * X.P i).trace ^ 3 =
        overlap (S.v k) (X.v i) ^ 3 * star (overlap (S.v k) (X.v i) ^ 3) := by
      rw [pair, star_pow, ← mul_pow, Complex.star_def, Complex.mul_conj]
    have cube : (∑ i, (S.P k * S.P i).trace ^ 3) = ∑ i, (S.P k * T.P i).trace ^ 3 := by
      rw [← sum_add_sum_compl (S.common T), ← sum_add_sum_compl (T.common S)]
      exact congrArg₂ (· + ·) (common_sums S T (fun Q => (S.P k * Q).trace ^ 3))
        (by simpa only [pair_cube] using e (S.v k))
    let c (i) := (5 * Complex.normSq (overlap (S.v k) (T.v i)) - 1) / 4
    have hc (i) : (c i : ℂ) = (5 * (S.P k * T.P i).trace - 1) / 4 := by
      simp only [c, pair]
      push_cast
      rfl
    obtain ⟨sqsum,cusum⟩ := powers S T k cube c hc
    obtain ⟨j,cj,zero⟩ := unique_one c sqsum cusum
    refine ⟨j,?_⟩
    have coord := T.coordinates (S.P k)
    simp only [S.tr_P, ← hc] at coord
    rw [← coord, sum_eq_single j, cj, Complex.ofReal_one, one_smul]
    · intro i _ ne
      rw [zero i ne, Complex.ofReal_zero, zero_smul]
    · simp
  choose f hf using existsLabel
  have inj : Function.Injective f := by
    intro i j h
    apply S.independent.injective
    rw [hf i, hf j, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), hf⟩

end Sic4.Seven
