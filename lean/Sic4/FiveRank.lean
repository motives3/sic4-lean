import Sic4.SixResidual
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! Eight functions with vanishing first moments on an eleven-ray residual list. -/
noncomputable section
namespace Sic4.Five
open Finset Matrix
open scoped Matrix

theorem common_count (S T : SIC) : (S.common T).card = (T.common S).card := by
  choose q hq using fun i hi => (S.mem_common T i).mp hi
  refine Finset.card_bij q ?_ ?_ ?_
  · intro i hi
    exact (T.mem_common S _).mpr ⟨i, (hq i hi).symm⟩
  · intro i hi j hj eq
    exact S.independent.injective ((hq i hi).trans ((congrArg T.P eq).trans (hq j hj).symm))
  · intro j hj
    obtain ⟨i, e⟩ := (T.mem_common S j).mp hj
    have hi := (S.mem_common T i).mpr ⟨j, e.symm⟩
    exact ⟨i, hi, T.independent.injective ((hq i hi).symm.trans e.symm)⟩

/-- A nonzero vector cannot have all its overlaps supported on at most six labels. -/
theorem residual_spans (T : SIC) (C : Finset Label) (h : C.card ≤ 6) (z : Vec)
    (ann : ∀ i ∈ Cᶜ, star (T.v i) ⬝ᵥ z = 0) : z = 0 := by
  let A : Mat := vecMulVec z (star z)
  let n : ℝ := ∑ j, Complex.normSq (z j)
  let p (i : Label) := Complex.normSq (star (T.v i) ⬝ᵥ z)
  have lift {ι : Type} (s : Finset ι) (u : ι → ℝ) :
      ((∑ i ∈ s, u i : ℝ) : ℂ) = ∑ i ∈ s, (u i : ℂ) :=
    map_sum Complex.ofRealHom u s
  have nz : star z ⬝ᵥ z = (n : ℂ) := by
    simp only [n, dotProduct, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, lift]
  have tr : A.trace = (n : ℂ) := by
    rw [show A = vecMulVec z (star z) by rfl, trace_vecMulVec, dotProduct_comm, nz]
  have square : A * A = (n : ℂ) • A := by
    unfold A
    rw [vecMulVec_mul_vecMulVec, nz, vecMulVec_smul]
  have pair (i) : (A * T.P i).trace = (p i : ℂ) := by
    unfold A p
    rw [SIC.P, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm z, Matrix.star_dotProduct z (T.v i),
      Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have zero (i) (hi : i ∉ C) : p i = 0 := by
    simp [p, ann i (mem_compl.mpr hi)]
  have first : (∑ i ∈ C, p i) = 4 * n := by
    rw [sum_subset (subset_univ C) (fun i _ hi => zero i hi)]
    apply Complex.ofReal_injective
    simpa only [pair, tr, lift, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      T.sum_tr A
  have second : 5 * (∑ i ∈ C, (p i)^2) = 4 * (n * n) + 4 * n * n := by
    rw [sum_subset (subset_univ C) (fun i _ hi => by rw [zero i hi]; norm_num)]
    apply Complex.ofReal_injective
    simpa only [pair, tr, square, trace_smul, smul_eq_mul, pow_two, lift,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat] using T.second_moment A A
  have pos : 0 ≤ ∑ i ∈ C, (p i - n)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    first, sum_const, nsmul_eq_mul] at pos
  have cap : (C.card : ℝ) ≤ 6 := by exact_mod_cast h
  have mul := mul_le_mul_of_nonneg_right cap (sq_nonneg n)
  have n0 : n = 0 := by nlinarith
  funext j
  have e := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => Complex.normSq_nonneg (z i))).mp n0 j (mem_univ _)
  exact Complex.normSq_eq_zero.mp e

/-- The eight residual evaluation rows lie in a space of dimension at
most seven, because their products with the four analysis columns vanish. -/
theorem vanish_eight (S T : SIC) (h : (S.common T).card = 5)
    (f : Fin 8 → Vec → ℂ) (hx : ∀ j, ∀ i ∈ (S.common T)ᶜ, f j (S.v i) = 0)
    (orth : ∀ j, ∀ u : Vec, (∑ i ∈ (S.common T)ᶜ, f j (S.v i) * (star (S.v i) ⬝ᵥ u)) =
      ∑ i ∈ (T.common S)ᶜ, f j (T.v i) * (star (T.v i) ⬝ᵥ u)) :
    ∃ c : Fin 8 → ℂ, c ≠ 0 ∧ ∀ i ∈ (T.common S)ᶜ, (∑ j, c j * f j (T.v i)) = 0 := by
  have size := (common_count T S).trans h
  let Y := ↥((T.common S)ᶜ)
  have card : Fintype.card Y = 11 := by
    dsimp only [Y]
    rw [Fintype.card_coe, card_compl, Fintype.card_fin, size]
  let M : Matrix (Fin 8) Y ℂ := Matrix.of fun j i => f j (T.v i.val)
  let N : Matrix Y (Fin 4) ℂ := Matrix.of fun i => star (T.v i.val)
  have full : Function.Injective N.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact residual_spans T _ (by omega) z fun i hi => congrFun hz (⟨i, hi⟩ : Y)
  have rk : N.rank = 4 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj full, Module.finrank_pi, Fintype.card_fin]
  have nm : M * N = 0 := by
    ext j k
    have eq := (orth j (Pi.single k 1)).symm
    rw [sum_eq_zero (s := (S.common T)ᶜ) (fun i hi => by rw [hx j i hi, zero_mul]),
      ← sum_attach ((T.common S)ᶜ)] at eq
    simp only [dotProduct_single_one] at eq
    exact eq
  have low := rank_add_rank_le_card_of_mul_eq_zero nm
  rw [card, rk] at low
  by_contra! no
  have inject : Function.Injective Mᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra ne
    obtain ⟨i, hi, bad⟩ := no c ne
    apply bad
    have e := congrFun hc (⟨i, hi⟩ : Y)
    rw [mulVecLin_apply, mulVec_transpose] at e
    exact e
  have high : Mᵀ.rank = 8 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj inject, Module.finrank_pi, Fintype.card_fin]
  rw [rank_transpose] at high
  omega

end Sic4.Five
