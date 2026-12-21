import Sic4.FivePencil

/-! Linear combinations of eight matrix pencils. -/

noncomputable section
namespace Sic4.Five

open Matrix Sic4.Six Finset
open scoped Matrix

def combine (N : Fin 8 → Pencil) (c : Fin 8 → ℂ) : Pencil := ∑ j, c j • N j

private theorem atVec_combine (N : Fin 8 → Pencil) (c : Fin 8 → ℂ) (z : Vec) :
    atVec (combine N c) z = ∑ j, c j • atVec (N j) z := by
  simp only [atVec, combine, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem pol_combine (N : Fin 8 → Pencil) (c : Fin 8 → ℂ) (x : Vec) :
    pol (combine N c) x = ∑ j, c j • pol (N j) x := by
  funext i
  simp only [pol, combine, Finset.sum_apply, Pi.smul_apply, Matrix.sum_mulVec,
    smul_mulVec, dotProduct_sum, dotProduct_smul]

theorem value_combine (N : Fin 8 → Pencil) (c : Fin 8 → ℂ) (x : Vec) :
    value (combine N c) x = ∑ j, c j * value (N j) x := by
  simp only [value, pol_combine, sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The extra differential row varies linearly after replacing the
other five measurements and the two border rows by their fixed values. -/
theorem jet_combine (A : Forms) (N : Fin 8 → Pencil) (c : Fin 8 → ℂ) (x : Vec) :
    jet A (combine N c) x = ∑ j, c j * jet A (N j) x := by
  obtain ⟨L, h⟩ := row_linear A k kr ks x x (star x)
  have changeRow :
      block (insertM A (atVec (combine N c) x)) x x k + left (pol (combine N c) x) =
        ∑ j, c j • (block (insertM A (atVec (N j) x)) x x k + left (pol (N j) x)) := by
    rw [atVec_combine, pol_combine]
    funext i
    cases i <;>
      simp [block, insertM, left, Finset.sum_apply, vecMul_sum, Matrix.sum_mulVec,
        vecMul_smul, smul_mulVec, smul_add, Finset.sum_add_distrib]
  simp only [jet, border_change, h, changeRow, map_sum, map_smul, smul_eq_mul]

theorem boundary_combine (N : Fin 8 → Pencil) (c : Fin 8 → ℂ) (z w : Vec) :
    w ⬝ᵥ (atVec (combine N c) z *ᵥ z) =
      ∑ j, c j * (w ⬝ᵥ (atVec (N j) z *ᵥ z)) := by
  simp only [atVec_combine, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

end Sic4.Five
