import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A determinant test for the pencil of the two endpoint forms.
The coefficient ring may be a polynomial ring. -/

namespace Sic4.Marked

open Matrix

/-- After taking the common isotropic plane as the first block, the
determinant is a square. No block or pencil member has to be invertible. -/
theorem pencil_square {R : Type*} [CommRing R] (B D : Matrix (Fin 2) (Fin 2) R) :
    (fromBlocks 0 B Bᵀ D).det = B.det ^ 2 := by
  let I : Matrix (Fin 2) (Fin 2) R := 1
  have swap : (fromBlocks I I I 0).det = 1 := by
    unfold I
    rw [det_fromBlocks_one₁₁, one_mul, zero_sub, det_neg, det_one, Fintype.card_fin]
    simp
  calc
    _ = (fromBlocks I I I 0 * fromBlocks 0 B Bᵀ D).det := by
      rw [det_mul, swap, one_mul]
    _ = _ := by
      unfold I
      rw [fromBlocks_multiply]
      simp only [one_mul, zero_mul, zero_add, add_zero, det_fromBlocks_zero₂₁,
        det_transpose, pow_two]

end Sic4.Marked
