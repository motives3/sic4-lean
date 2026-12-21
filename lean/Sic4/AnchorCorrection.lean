import Sic4.AnchorRange
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Correct a proposed nullspace matrix by changing only the pivot rows.
The pivot estimate is imposed on the left preconditioned matrix, so the
correction does not require the singular values of the original matrix. -/
noncomputable section
namespace Sic4.Anchor.Correction
open Finset Matrix

set_option maxHeartbeats 600000

variable {I J R L : Type*} [Fintype I] [Fintype J] [Fintype R]

/-- Squared Frobenius norm, for rectangular matrices. -/
def sq (Y : Matrix I J ℝ) : ℝ := ∑ i, ∑ j, Y i j ^ 2

theorem sq_nonnegative (Y : Matrix I J ℝ) : 0 ≤ sq Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sq_mul (X : Matrix R I ℝ) (Y : Matrix I J ℝ) :
    sq (X * Y) ≤ sq X * sq Y := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, X i k ^ 2) * (∑ k, Y k j ^ 2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        sum_mul_sq_le_sq_mul_sq univ (X i) (fun k => Y k j)
    _ = _ := by
      have flip : (∑ j, ∑ k, Y k j ^ 2) = sq Y := sum_comm
      simp only [← mul_sum, flip]
      rw [← sum_mul]
      rfl

theorem sq_add (X Y : Matrix I J ℝ) :
    sq (X + Y) ≤ 2 * sq X + 2 * sq Y := by
  simp only [sq, Matrix.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg (X i j - Y i j)]

private theorem sq_zero (Y : Matrix I J ℝ) (h : sq Y ≤ 0) : Y = 0 := by
  ext i j
  have ha : Y i j ^ 2 ≤ ∑ j, Y i j ^ 2 :=
    single_le_sum (f := fun j => Y i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hb : (∑ j, Y i j ^ 2) ≤ sq Y :=
    single_le_sum (f := fun i => ∑ j, Y i j ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  change Y i j = 0
  nlinarith only [ha,hb,h]

variable [DecidableEq R]

/-- The factor 4 is valid even for the non-strict squared error bound 1/4. -/
theorem pivot_lower (B : Matrix R R ℝ) (hB : sq (B - 1) ≤ 1 / 4)
    (U : Matrix R J ℝ) : sq U ≤ 4 * sq (B * U) := by
  have a : sq ((B - 1) * U) ≤ 1 / 4 * sq U :=
    (sq_mul _ _).trans (mul_le_mul_of_nonneg_right hB (sq_nonnegative U))
  have b : sq U ≤ 2 * sq (B * U) + 2 * sq ((B - 1) * U) := by
    have e : B * U + -((B - 1) * U) = U := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      abel
    have neg (M : Matrix R J ℝ) : sq (-M) = sq M := by
      simp only [sq, Matrix.neg_apply, neg_sq]
    have d := sq_add (B * U) (-((B - 1) * U))
    rw [e,neg] at d
    exact d
  linarith only [a,b]

theorem pivot_solve (B : Matrix R R ℝ) (hB : sq (B - 1) ≤ 1 / 4)
    (V : Matrix R J ℝ) : ∃ U, B * U = V := by
  let f : Module.End ℝ (Matrix R J ℝ) :=
    { toFun := fun U => B * U
      map_add' := fun U W => Matrix.mul_add _ _ _
      map_smul' := fun c U => Matrix.mul_smul _ _ _ }
  have inj : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply sq_zero
    have h := pivot_lower B hB (x-y)
    change B * x = B * y at he
    simpa [Matrix.mul_sub, he, sq] using h
  exact LinearMap.injective_iff_surjective.mp inj V

variable [DecidableEq I]

/-- Inclusion of the selected pivot coordinates. -/
def embed (pivot : R ↪ I) : Matrix I R ℝ :=
  Matrix.of fun i j => if pivot j = i then 1 else 0

omit [DecidableEq R] [Fintype R] in
theorem mul_embed (pivot : R ↪ I) (W : Matrix L I ℝ) :
    W * embed pivot = W.submatrix id pivot := by
  ext i j
  simp [embed,Matrix.mul_apply]

omit [DecidableEq R] in
theorem sq_embed (pivot : R ↪ I) (U : Matrix R J ℝ) :
    sq (embed pivot * U) = sq U := by
  have e (i : I) (j : J) : (embed pivot * U) i j ^ 2 =
      ∑ k, if pivot k = i then U k j ^ 2 else 0 := by
    by_cases h : ∃ k, pivot k = i
    · obtain ⟨k,rfl⟩ := h
      have unique (l : R) (_hl : l ∈ univ) (ne : l ≠ k) : pivot l ≠ pivot k :=
        fun he => ne (pivot.injective he)
      simp only [embed, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [sum_eq_single_of_mem k (mem_univ k) (fun l hl ne => if_neg (unique l hl ne)),
        sum_eq_single_of_mem k (mem_univ k) (fun l hl ne => if_neg (unique l hl ne))]
      simp
    · push_neg at h
      simp [embed, Matrix.mul_apply, h]
  simp only [sq, e]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp

omit [DecidableEq R] [DecidableEq I] [Fintype R] in
theorem ker_of_large_rank (A : Matrix L I ℝ) (W : Matrix R I ℝ)
    (rk : A.rank ≤ W.rank)
    (shrink : LinearMap.ker A.mulVecLin ≤ LinearMap.ker W.mulVecLin) :
    LinearMap.ker A.mulVecLin = LinearMap.ker W.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le shrink
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have w := W.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank at rk
  omega

omit [DecidableEq I] in
theorem correct (A : Matrix L I ℝ) (row : R → L) (pivot : R ↪ I)
    (X : Matrix R R ℝ) (Y : Matrix I J ℝ)
    (rankA : A.rank ≤ Fintype.card R)
    (hB : sq (X * A.submatrix row pivot - 1) ≤ 1 / 4)
    (hY : sq (X * A.submatrix row id * Y) ≤ 1 / 2^52) :
    ∃ K : Matrix I J ℝ, A * K = 0 ∧ sq (K - Y) ≤ 1 / 2^50 := by
  classical
  let W := X * A.submatrix row id
  let P := embed pivot
  have idB : W * P = X * A.submatrix row pivot := by
    unfold W P
    rw [Matrix.mul_assoc, mul_embed]
    rfl
  rw [← idB] at hB
  have rankW : Fintype.card R ≤ W.rank := by
    obtain ⟨Q,hQ⟩ := pivot_solve (W * P) hB (1 : Matrix R R ℝ)
    rw [Matrix.mul_assoc] at hQ
    simpa only [hQ, Matrix.rank_one] using Matrix.rank_mul_le_left W (P * Q)
  have inc : LinearMap.ker A.mulVecLin ≤ LinearMap.ker W.mulVecLin := by
    intro x h
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
    have rows : (A.submatrix row id).mulVecLin x = 0 := by
      exact funext fun i => congrFun h (row i)
    unfold W
    rw [LinearMap.mem_ker, Matrix.mulVecLin_mul, LinearMap.comp_apply, rows, map_zero]
  have same := ker_of_large_rank A W (rankA.trans rankW) inc
  obtain ⟨U,hu⟩ := pivot_solve (W * P) hB (W * Y)
  let K := Y - P * U
  have wk : W * K = 0 := by
    unfold K
    rw [Matrix.mul_sub, ← Matrix.mul_assoc,hu, sub_self]
  refine ⟨K, ?_, ?_⟩
  · have col (j : J) : (fun i => K i j) ∈ LinearMap.ker W.mulVecLin := by
      rw [LinearMap.mem_ker]
      exact funext fun i => congrFun (congrFun wk i) j
    ext i j
    have a := col j
    rw [← same, LinearMap.mem_ker] at a
    exact congrFun a i
  · have e : K - Y = -(P * U) := by unfold K; abel
    have neg (M : Matrix I J ℝ) : sq (-M) = sq M := by
      simp only [sq, Matrix.neg_apply, neg_sq]
    have b := pivot_lower (W * P) hB U
    rw [hu] at b
    change sq (W * Y) ≤ _ at hY
    rw [e,neg,show sq (P * U) = sq U from sq_embed pivot U]
    linarith only [b, hY]

omit [DecidableEq R] [DecidableEq I] in
theorem sq_pivots (N : Matrix R I ℝ) (pivot : R ↪ I) :
    sq (N.submatrix id pivot) ≤ sq N := by
  refine sum_le_sum fun i _ => ?_
  have h : (∑ j ∈ univ.map pivot, N i j ^ 2) ≤ ∑ j, N i j ^ 2 :=
    sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [sum_map] at h
  exact h

omit [DecidableEq I] in
/-- The arithmetic bounds on the rounded constraints suffice for the
exact correction. The pivot column indices must be distinct. -/
theorem correct_of_truncation (A : Matrix L I ℝ) (row : R → L) (pivot : R ↪ I)
    (X : Matrix R R ℝ) (Y : Matrix I J ℝ) (N₀ : Matrix R I ℝ)
    (rankA : A.rank ≤ Fintype.card R)
    (hX : sq X ≤ 2^40) (hY : sq Y ≤ 40^2)
    (hN : sq (A.submatrix row id - N₀) ≤ 1 / 2^160)
    (hB : sq (X * N₀.submatrix id pivot - 1) ≤ 1 / 16)
    (hR : sq (X * N₀ * Y) ≤ 1 / 2^54) :
    ∃ K : Matrix I J ℝ, A * K = 0 ∧ sq (K - Y) ≤ 1 / 2^50 := by
  let Δ := A.submatrix row id - N₀
  have sm : sq (X * Δ) ≤ 2^40 * (1 / 2^160) :=
    (sq_mul X Δ).trans (mul_le_mul hX hN (sq_nonnegative Δ) (by positivity))
  apply correct A row pivot X Y rankA
  · have ss : sq (X * Δ.submatrix id pivot) ≤ 2^40 * (1 / 2^160) :=
      (sq_mul X _).trans (mul_le_mul hX ((sq_pivots Δ pivot).trans hN)
        (sq_nonnegative _) (by positivity))
    have e : X * N₀.submatrix id pivot - 1 + X * Δ.submatrix id pivot =
        X * A.submatrix row pivot - 1 := by
      have u : Δ.submatrix id pivot = A.submatrix row pivot - N₀.submatrix id pivot := rfl
      rw [u, Matrix.mul_sub]
      abel
    have d := sq_add (X * N₀.submatrix id pivot - 1) (X * Δ.submatrix id pivot)
    rw [e] at d
    linarith only [ss, hB, d]
  · have ss : sq (X * Δ * Y) ≤ 2^40 * (1 / 2^160) * 40^2 :=
      (sq_mul _ _).trans (mul_le_mul sm hY (sq_nonnegative _) (by positivity))
    have e : X * N₀ * Y + X * Δ * Y = X * A.submatrix row id * Y := by
      unfold Δ
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have d := sq_add (X * N₀ * Y) (X * Δ * Y)
    rw [e] at d
    linarith only [ss, hR, d]
end Sic4.Anchor.Correction
