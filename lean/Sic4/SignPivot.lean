import Sic4.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-! A rank-two difference matrix is determined by a flipped pair of labels.
Four mutually flipped labels would violate the resulting product formula. -/

namespace Sic4.SIC
open Matrix

private theorem flip_minor (D : Matrix Label Label ℂ) (rk : D.rank ≤ 2)
    (r c : Fin 3 → Label) : (D.submatrix r c).det = 0 := by
  have hr := rank_submatrix_le r (Equiv.refl Label) D
  have hc := rank_submatrix_le c (Equiv.refl (Fin 3)) (D.submatrix r (Equiv.refl Label))ᵀ
  rw [rank_transpose] at hc
  have h : (D.submatrix r c)ᵀ.rank ≤ 2 := hc.trans (hr.trans rk)
  rw [rank_transpose] at h
  by_contra e
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e)
  rw [rank_of_isUnit _ u, Fintype.card_fin] at h
  exact (by decide : ¬ 3 ≤ 2) h

/-- Pivoting on a nonzero pair recovers every entry, including diagonal entries. -/
theorem flip_cross (D : Matrix Label Label ℂ) (rk : D.rank ≤ 2) (diag : ∀ i, D i i = 0)
    {i j : Label} (ij : D i j ≠ 0) (ji : D j i ≠ 0) (k l : Label) :
    D k l = D k j * D i l / D i j + D k i * D j l / D j i := by
  have e := flip_minor D rk ![i,j,k] ![i,j,l]
  rw [det_fin_three] at e
  change D i i * D j j * D k l - D i i * D j l * D k j - D i j * D j i * D k l +
    D i j * D j l * D k i + D i l * D j i * D k j - D i l * D j j * D k i = 0 at e
  rw [diag i, diag j] at e
  field_simp
  linear_combination -e

/-- After choosing the pivot, the products on the remaining labels have
the form `2 * x k * x l + 8/5`. This holds also when the labels coincide. -/
private theorem flip_product (D : Matrix Label Label ℂ) (rk : D.rank ≤ 2)
    (diag : ∀ i, D i i = 0) (i j k l : Label) (ij : D i j * D j i = 4/5)
    (ki : D k i * D i k = 4/5) (kj : D k j * D j k = 4/5)
    (li : D l i * D i l = 4/5) (lj : D l j * D j l = 4/5) :
    D k l * D l k =
      2 * (D k j * D i k / D i j) * (D l j * D i l / D i j) + 8/5 := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp
    (show D i j * D j i ≠ 0 by rw [ij]; norm_num)
  have zero (u : Label) : D u i * D j u / D j i = -(D u j * D i u / D i j) := by
    have e := flip_cross D rk diag a b u u
    rw [diag] at e
    linear_combination -e
  rw [flip_cross D rk diag a b k l, flip_cross D rk diag a b l k]
  calc
    _ = (D k j * D i k / D i j) * (D l j * D i l / D i j) +
        (D k i * D j k / D j i) * (D l i * D j l / D j i) +
        ((D k j * D j k) * (D l i * D i l) + (D k i * D i k) * (D l j * D j l)) /
          (D i j * D j i) := by ring
    _ = _ := by rw [zero k, zero l, ki, kj, li, lj, ij]; ring

/-- A zero-diagonal matrix of rank at most two cannot contain a four-clique
of pairs with common nonzero product `4/5`. No Hermitian assumption is needed. -/
theorem no_four_flip (D : Matrix Label Label ℂ) (rk : D.rank ≤ 2)
    (diag : ∀ i, D i i = 0) (p : Fin 4 → Label)
    (pairs : ∀ i j, i ≠ j → D (p i) (p j) * D (p j) (p i) = 4/5) : False := by
  let x (k : Fin 4) := D (p k) (p 1) * D (p 0) (p k) / D (p 0) (p 1)
  have prod (k l : Fin 4) (ka : k ≠ 0) (kb : k ≠ 1) (la : l ≠ 0) (lb : l ≠ 1) :
      D (p k) (p l) * D (p l) (p k) = 2 * x k * x l + 8/5 :=
    flip_product D rk diag _ _ _ _ (pairs 0 1 (by decide))
      (pairs k 0 ka) (pairs k 1 kb) (pairs l 0 la) (pairs l 1 lb)
  have sq (k : Fin 4) (ka : k ≠ 0) (kb : k ≠ 1) : x k ^ 2 = -4/5 := by
    have e := prod k k ka kb ka kb
    rw [diag] at e
    linear_combination -e / 2
  have cross : x 2 * x 3 = -2/5 := by
    have e := prod 2 3 (by decide) (by decide) (by decide) (by decide)
    rw [pairs 2 3 (by decide)] at e
    linear_combination -e / 2
  have e := congrArg (fun z : ℂ => z ^ 2) cross
  dsimp only at e
  rw [mul_pow, sq 2 (by decide) (by decide), sq 3 (by decide) (by decide)] at e
  norm_num at e

end Sic4.SIC
