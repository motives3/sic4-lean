import Sic4.Reciprocal
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact rank and a converse for reciprocal Gram matrices.
A factorization through a smaller image is padded to four dimensions,
so the converse takes a rank upper bound as its only linear hypothesis. -/

noncomputable section
namespace Sic4.Reciprocal
open Matrix

variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

include R in
theorem four_ne_zero : (4 : K) ≠ 0 := by
  intro h
  apply R.ne
  linear_combination R.forced_angle - c * h

include R in
theorem five_ne_zero : (5 : K) ≠ 0 := left_ne_zero_of_mul (R.forced_angle.symm ▸ one_ne_zero)

include R in
theorem two_ne_zero : (2 : K) ≠ 0 := by
  intro h
  apply R.four_ne_zero
  linear_combination 2 * h

include R in
theorem characteristic : ringChar K ≠ 2 ∧ ringChar K ≠ 5 := by
  have hn : (ringChar K : K) = 0 := (ringChar.spec K _).mpr dvd_rfl
  constructor
  · intro h
    rw [h, Nat.cast_ofNat] at hn
    exact R.two_ne_zero hn
  · intro h
    rw [h, Nat.cast_ofNat] at hn
    exact R.five_ne_zero hn

def columns : Matrix (Fin 4) Label K := Matrix.of fun i j => R.u j i
def rows : Matrix Label (Fin 4) K := Matrix.of R.v
def gramMatrix : Matrix Label Label K := Matrix.of R.gram

theorem gram_factor : R.gramMatrix = R.rows * R.columns := by
  ext i j
  rfl

theorem columns_rows : R.columns * R.rows = (4:K) • (1 : MatK K) := by
  rw [← R.tight R.forced_angle]
  ext i j
  simp only [columns, rows, P, Matrix.mul_apply, Matrix.of_apply, vecMulVec_apply,
    Matrix.sum_apply]

theorem gram_rank : R.gramMatrix.rank = 4 := by
  let L := (4:K)⁻¹ • R.columns
  have lr : L * R.rows = (1 : MatK K) := by
    unfold L
    rw [Matrix.smul_mul, R.columns_rows, smul_smul,
      inv_mul_cancel₀ R.four_ne_zero, one_smul]
  have h : L * R.gramMatrix * ((4:K)⁻¹ • R.rows) = (1 : MatK K) := by
    rw [R.gram_factor, ← Matrix.mul_assoc, lr, Matrix.one_mul, Matrix.mul_smul, R.columns_rows,
      smul_smul, inv_mul_cancel₀ R.four_ne_zero, one_smul]
  have lower : (1 : MatK K).rank ≤ R.gramMatrix.rank := by
    calc
      _ = (L * R.gramMatrix * ((4:K)⁻¹ • R.rows)).rank := by rw [h]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [rank_one, Fintype.card_fin] at lower
  refine le_antisymm ?_ lower
  rw [R.gram_factor]
  exact (rank_mul_le_left _ _).trans (R.rows.rank_le_card_width.trans_eq (Fintype.card_fin _))


/-- Every matrix of rank at most four factors through four coordinates. -/
theorem rank_factor (A : Matrix Label Label K) (hr : A.rank ≤ 4) :
    ∃ V : Matrix Label (Fin 4) K, ∃ U : Matrix (Fin 4) Label K, A = V * U := by
  let L := A.mulVecLin
  let M := LinearMap.range L
  let D := Fin (4-A.rank) → K
  have hd : Module.finrank K (M × D) = Module.finrank K (Fin 4 → K) := by
    rw [Module.finrank_prod]
    have hn : Module.finrank K M = A.rank := rfl
    have hp : Module.finrank K D = 4 - A.rank :=
      (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin _)
    rw [hn, hp, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd
  let f : (Label → K) →ₗ[K] (Fin 4 → K) :=
    e.toLinearMap.comp ((LinearMap.inl K M D).comp L.rangeRestrict)
  let g : (Fin 4 → K) →ₗ[K] (Label → K) :=
    M.subtype.comp ((LinearMap.fst K M D).comp e.symm.toLinearMap)
  refine ⟨g.toMatrix', f.toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change L x = (e.symm (e (L.rangeRestrict x, 0))).1.val
  rw [e.symm_apply_apply]
  rfl

/-- Bilinear reciprocal Gram conditions and rank at most four recover
a reciprocal system, without a positivity or separability assumption. -/
theorem of_gram_rank_le (A : Matrix Label Label K) (hr : A.rank ≤ 4)
    (hu : ∀ i, A i i = 1) (ha : ∀ i j, i ≠ j → A i j * A j i = c) (hn : c ≠ 1) :
    ∃ R : Reciprocal K c, R.gramMatrix = A := by
  obtain ⟨V, U, rfl⟩ := rank_factor A hr
  let T : Reciprocal K c := ⟨U.col, V.row, hu, ha, hn⟩
  exact ⟨T, rfl⟩

theorem gram_iff (A : Matrix Label Label K) :
    (∃ R : Reciprocal K c, R.gramMatrix = A) ↔
      A.rank ≤ 4 ∧ (∀ i, A i i = 1) ∧ (∀ i j, i ≠ j → A i j * A j i = c) ∧ c ≠ 1 := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.gram_rank.le, T.unit, T.angle, T.ne⟩
  · rintro ⟨hr, hu, ha, hn⟩
    exact of_gram_rank_le A hr hu ha hn

end Sic4.Reciprocal
