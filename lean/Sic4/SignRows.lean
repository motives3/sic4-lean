import Sic4.Trade
import Mathlib.Analysis.Complex.Basic

/-! Rank loss when two completions have common Gram rows and columns. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix ComplexOrder

variable (S : SIC)

def signGram : Matrix Label Label ℂ := Matrix.of fun i j => overlap (S.v i) (S.v j)

theorem signGram_rank : S.signGram.rank ≤ 4 := by
  let A : Matrix (Fin 4) Label ℂ := .of fun k i => S.v i k
  have h : S.signGram = Aᴴ * A := by ext i j; rfl
  rw [h, rank_conjTranspose_mul_self]
  exact A.rank_le_card_height.trans_eq (Fintype.card_fin _)

/-- The common columns lie in both column spaces. Their span meets the
column space of the difference trivially, since restricting a Gram column
combination to its own support detects whether it vanishes. -/
theorem common_rank_bound (T : Matrix Label Label ℂ) (s : Finset Label)
    (rows : ∀ i ∈ s, ∀ j, S.signGram i j = T i j)
    (cols : ∀ i ∈ s, ∀ j, S.signGram j i = T j i) :
    (S.signGram - T).rank + 2 * (Matrix.of fun (k : Fin 4) (i : s) => S.v i.val k).rank ≤
      S.signGram.rank + T.rank := by
  let A : Matrix (Fin 4) Label ℂ := .of fun k i => S.v i k
  let B : Matrix (Fin 4) s ℂ := .of fun k i => S.v i.val k
  let Y := Aᴴ * B
  let U := LinearMap.range S.signGram.mulVecLin
  let V := LinearMap.range T.mulVecLin
  let W := LinearMap.range Y.mulVecLin
  let D := LinearMap.range (S.signGram - T).mulVecLin
  have lower : B.rank ≤ Y.rank := by
    have h : Bᴴ * B = Y.submatrix Subtype.val (Equiv.refl s) := by ext i j; rfl
    rw [← rank_conjTranspose_mul_self B, h]
    exact rank_submatrix_le _ _ _
  have common : W ≤ U ⊓ V := by
    unfold W U V
    rw [range_mulVecLin, range_mulVecLin, range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i.val, rfl⟩,
      Submodule.subset_span ⟨i.val, funext fun j => (cols i.val i.property j).symm⟩⟩
  have diff : D ≤ U ⊔ V := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, sub_mulVec]
    exact Submodule.sub_mem _ ((show U ≤ U ⊔ V from le_sup_left) ⟨x, rfl⟩)
      ((show V ≤ U ⊔ V from le_sup_right) ⟨x, rfl⟩)
  have disj : Disjoint D W := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hz : y ∈ LinearMap.ker (Bᴴ * B).mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext i
      change (Y.mulVecLin y) i.val = 0
      rw [hy, mulVecLin_apply, mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [sub_apply, rows i.val i.property j,
        sub_self, zero_mul]
    rw [ker_mulVecLin_conjTranspose_mul_self, LinearMap.mem_ker] at hz
    rw [← hy, show Y = Aᴴ * B from rfl, mulVecLin_mul, LinearMap.comp_apply, hz, map_zero]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq D W
  rw [disj.eq_bot, finrank_bot] at h₂
  have h₃ := Submodule.finrank_mono common
  have h₄ := Submodule.finrank_mono
      (sup_le diff (common.trans (inf_le_left.trans le_sup_left)) : D ⊔ W ≤ U ⊔ V)
  change B.rank ≤ Module.finrank ℂ W at lower
  change Module.finrank ℂ D + 2 * B.rank ≤ Module.finrank ℂ U + Module.finrank ℂ V
  omega

theorem common_rows_rank (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (s : Finset Label) (rows : ∀ i ∈ s, ∀ j, S.signGram i j = T i j)
    (cols : ∀ i ∈ s, ∀ j, S.signGram j i = T j i) :
    (3 ≤ s.card → (S.signGram - T).rank ≤ 2) ∧ (7 ≤ s.card → S.signGram = T) := by
  let B : Matrix (Fin 4) s ℂ := .of fun k i => S.v i.val k
  have bound : (S.signGram - T).rank + 2 * B.rank ≤ 8 :=
    (S.common_rank_bound T s rows cols).trans (Nat.add_le_add S.signGram_rank rt)
  constructor
  · intro hs
    have hr : 3 ≤ B.rank := by
      rw [rank_eq_finrank_span_cols]
      refine (S.trade_span_three s hs).trans (Submodule.finrank_mono (Submodule.span_mono ?_))
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    omega
  · intro hs
    have inj : Function.Injective Bᵀ.mulVecLin := by
      apply LinearMap.ker_eq_bot.mp
      apply ker_mulVecLin_eq_bot_iff.mpr
      intro x hx
      have h := S.orthogonal_seven s hs (star x) (by
        intro i hi
        rw [overlap, star_star, dotProduct_comm]
        exact congrFun hx ⟨i, hi⟩)
      simpa using congrArg star h
    have hr : B.rank = 4 := by
      rw [← rank_transpose, rank, LinearMap.finrank_range_of_inj inj,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hz : (S.signGram - T).rank = 0 := by omega
    rw [rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hz
    apply sub_eq_zero.mp
    ext i j
    have h : (S.signGram - T).col j ∈ (⊥ : Submodule ℂ (Label → ℂ)) :=
      hz ▸ Submodule.subset_span (Set.mem_range_self j)
    exact congrFun ((Submodule.mem_bot ℂ).mp h) i

end Sic4.SIC
