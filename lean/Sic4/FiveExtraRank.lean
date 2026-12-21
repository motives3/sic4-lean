import Sic4.FiveRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! A ten-ray residual list and one additional linear constraint. -/
noncomputable section
namespace Sic4.Five
open Finset Matrix
open scoped Matrix

/-- The extra equation occupies the last of eleven columns. The four
analysis columns, extended by zero, still give four independent relations. -/
theorem vanish_extra (S T : SIC) (h : (S.common T).card = 6)
    (f : Fin 8 → Vec → ℂ) (hx : ∀ j, ∀ i ∈ (S.common T)ᶜ, f j (S.v i) = 0)
    (orth : ∀ j, ∀ u : Vec, (∑ i ∈ (S.common T)ᶜ, f j (S.v i) * (star (S.v i) ⬝ᵥ u)) =
      ∑ i ∈ (T.common S)ᶜ, f j (T.v i) * (star (T.v i) ⬝ᵥ u))
    (extra : Fin 8 → ℂ) :
    ∃ c : Fin 8 → ℂ, c ≠ 0 ∧ (∀ i ∈ (T.common S)ᶜ, (∑ j, c j * f j (T.v i)) = 0) ∧
      (∑ j, c j * extra j) = 0 := by
  have size := (common_count T S).trans h
  let Y := ↥((T.common S)ᶜ)
  have card : Fintype.card (Option Y) = 11 := by
    dsimp only [Y]
    rw [Fintype.card_option, Fintype.card_coe, card_compl, Fintype.card_fin, size]
  let M : Matrix (Fin 8) (Option Y) ℂ := Matrix.of fun j i =>
    i.elim (extra j) (fun k => f j (T.v k.val))
  let N : Matrix (Option Y) (Fin 4) ℂ := Matrix.of fun i =>
    i.elim (0 : Vec) (fun k => star (T.v k.val))
  have full : Function.Injective N.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact residual_spans T _ (by omega) z fun i hi => congrFun hz (some (⟨i, hi⟩ : Y))
  have rk : N.rank = 4 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj full, Module.finrank_pi, Fintype.card_fin]
  have nm : M * N = 0 := by
    ext j k
    have eq := (orth j (Pi.single k 1)).symm
    rw [sum_eq_zero (s := (S.common T)ᶜ) (fun i hi => by rw [hx j i hi, zero_mul]),
      ← sum_attach ((T.common S)ᶜ)] at eq
    simp only [dotProduct_single_one] at eq
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [N, M, Matrix.of_apply, Option.elim, Pi.zero_apply, mul_zero, zero_add]
    exact eq
  have low := rank_add_rank_le_card_of_mul_eq_zero nm
  rw [card, rk] at low
  by_contra no
  have inject : Function.Injective Mᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra ne
    rw [mulVecLin_apply, mulVec_transpose] at hc
    exact no ⟨c, ne, fun i hi => congrFun hc (some (⟨i, hi⟩ : Y)), congrFun hc none⟩
  have high : Mᵀ.rank = 8 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj inject, Module.finrank_pi, Fintype.card_fin]
  rw [rank_transpose] at high
  omega

end Sic4.Five
