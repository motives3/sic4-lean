import Sic4.PoleThreeBlocks
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A triangle gives three pivots. A five-row minor bounds the remaining
matrix by rank one, with no division by a residual entry. -/

namespace Sic4.PolePartition
open Matrix
open scoped Classical
variable {ι 𝕜 : Type} [Field 𝕜] {N : Matrix ι ι 𝕜}

private theorem triangle_positions : ∀ i j : Fin 3,
    j = i ∨ j + 1 = i ∨ j + 1 + 1 = i := by decide

private theorem triangle_diagonal (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (t : Fin 3 → ι) (arc : ∀ i, N (t i) (t (i+1)) ≠ 0) :
    N.submatrix t (fun j => t (j+1)) = diagonal (fun i => N (t i) (t (i+1))) := by
  ext i j
  by_cases e : j = i
  · subst j
    rw [diagonal_apply_eq]
    rfl
  rw [diagonal_apply_ne _ (Ne.symm e)]
  change N (t i) (t (j+1)) = 0
  rcases triangle_positions i j with h|h|h
  · exact (e h).elim
  · rw [h]
    by_contra hn
    exact hn (oriented hn)
  · rw [← h]
    exact oriented (arc (j+1))

variable [Fintype ι]

theorem triangle_residual (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (rk : N.rank ≤ 4) (t : Fin 3 → ι) (arc : ∀ i, N (t i) (t (i+1)) ≠ 0) :
    ∃ R : ι → ι → 𝕜,
      (∀ x y, N x y = (∑ i : Fin 3, (N x (t (i+1)) / N (t i) (t (i+1))) * N (t i) y) + R x y) ∧
      ∀ x y z w, R x y * R z w = R x w * R z y := by
  let c (i : Fin 3) := t (i+1)
  let d (i : Fin 3) := N (t i) (c i)
  let R (x y : ι) := N x y - ∑ i, N x (c i) / d i * N (t i) y
  refine ⟨R, fun x y => by dsimp [R,d,c]; abel, ?_⟩
  intro x y z w
  let r : Fin 2 → ι := ![x,z]
  let q : Fin 2 → ι := ![y,w]
  have small : RankLE N Set.univ Set.univ 4 := by
    apply rowRankLE_of_rank
    exact (Matrix.rank_submatrix_le _ (Equiv.refl ι) N).trans rk
  have hm := small (Sum.elim t r) (Sum.elim c q)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) (by simp)
  have he : N.submatrix (Sum.elim t r) (Sum.elim c q) =
      Matrix.fromBlocks (N.submatrix t c) (N.submatrix t q) (N.submatrix r c) (N.submatrix r q) := by
    ext a b
    cases a <;> cases b <;> rfl
  have hd : N.submatrix t c = diagonal d := triangle_diagonal oriented t arc
  have hn : (diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => arc i)
  letI := Matrix.invertibleOfIsUnitDet (diagonal d) (isUnit_iff_ne_zero.mpr hn)
  have hinv : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    have hu : (fun i => d i * (d i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (arc i)
    rw [hu,diagonal_one]
  rw [he,hd,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,hinv] at hm
  have hs := (mul_eq_zero.mp hm).resolve_left hn
  have hres : N.submatrix r q - N.submatrix r c * diagonal (fun i => (d i)⁻¹) * N.submatrix t q =
      Matrix.of (fun i j => R (r i) (q j)) := by
    ext i j
    rw [Matrix.sub_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, submatrix_apply, Matrix.of_apply, R, div_eq_mul_inv]
  rw [hres,det_fin_two] at hs
  exact sub_eq_zero.mp hs

end Sic4.PolePartition
