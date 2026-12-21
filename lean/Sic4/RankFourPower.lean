import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local algebra for the rank-four branch of the entrywise power. -/

namespace Sic4.Power
open Matrix

variable {K : Type*} [Field K]

/-- At fixed column, an off-diagonal quotient determines the row
parameter. The equation has been cleared of denominators. -/
theorem parameter_unique {c d r s : K} (hrs : r ≠ s)
    (h : (1 + c * s) * (1 + d * r) = (1 + d * s) * (1 + c * r)) :
    c = d := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r - s) * (c - d) = 0 by
    linear_combination -h)).resolve_left
  exact sub_ne_zero.mpr hrs

/-- Two nonzero contributions in the same column have the same quotient
if they both obey the off-diagonal cancellation identity. -/
theorem column_ratio {a b d e p q : K} (hq : q ≠ 0)
    (h : p * a + q * b = 0) (k : p * d + q * e = 0) : b * d = e * a := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show q * (b * d - e * a) = 0 by
    linear_combination d * h - a * k)).resolve_left
  exact hq

/-- Sylvester's inequality, by restricting the first map to the image
of the second and bounding the kernel of that restriction. -/
theorem product_rank {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m K) (B : Matrix m n K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card m := by
  let f := A.mulVecLin
  let g := B.mulVecLin
  let R := LinearMap.range g
  let r := f.domRestrict R
  let inc : LinearMap.ker r →ₗ[K] LinearMap.ker f :=
    (R.subtype.comp (LinearMap.ker r).subtype).codRestrict (LinearMap.ker f)
      (fun x => x.property)
  have hi : Function.Injective inc := by
    intro x y he
    have h := congrArg (fun u : LinearMap.ker f => u.val) he
    exact Subtype.ext (Subtype.ext h)
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  have hh : Module.finrank K (LinearMap.range (f.comp g)) + Module.finrank K (LinearMap.ker r) =
      Module.finrank K R := by
    rw [LinearMap.range_comp, ← LinearMap.range_domRestrict]
    exact r.finrank_range_add_finrank_ker
  have hv := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hv
  rw [Matrix.rank, Matrix.rank, Matrix.rank, mulVecLin_mul]
  change Module.finrank K (LinearMap.range f) + Module.finrank K R ≤
    Module.finrank K (LinearMap.range (f.comp g)) + Fintype.card m
  omega

/-- The factor indexed by the two row coordinates. -/
def rowTensor (X U : Matrix (Fin 16) (Fin 4) K) :
    Matrix (Fin 16) (Fin 4 × Fin 4) K := fun i a => X i a.1 * U i a.2

/-- The factor indexed by the two column coordinates. -/
def colTensor (Y V : Matrix (Fin 4) (Fin 16) K) :
    Matrix (Fin 4 × Fin 4) (Fin 16) K := fun a j => Y a.1 j * V a.2 j

theorem tensor_entry (X U : Matrix (Fin 16) (Fin 4) K)
    (Y V : Matrix (Fin 4) (Fin 16) K) (i j : Fin 16) :
    (rowTensor X U * colTensor Y V) i j = (X * Y) i j * (U * V) i j := by
  simp only [Matrix.mul_apply, rowTensor, colTensor, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The entrywise product of two factorizations through four dimensions
cannot have rank at most four if both tensor ranks are at least eleven. -/
theorem tensor_obstruction (X U : Matrix (Fin 16) (Fin 4) K)
    (Y V : Matrix (Fin 4) (Fin 16) K) (M : Matrix (Fin 16) (Fin 16) K)
    (he : ∀ i j, M i j = (X * Y) i j * (U * V) i j)
    (hr : 11 ≤ (rowTensor X U).rank) (hc : 11 ≤ (colTensor Y V).rank) :
    6 ≤ M.rank := by
  have h : rowTensor X U * colTensor Y V = M := by
    ext i j
    exact (tensor_entry X U Y V i j).trans (he i j).symm
  have hl := product_rank (rowTensor X U) (colTensor Y V)
  rw [h, Fintype.card_prod, Fintype.card_fin] at hl
  omega

end Sic4.Power
