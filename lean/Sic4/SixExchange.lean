import Sic4.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Exchange of two rows when all other rows annihilate one column. -/

noncomputable section
namespace Sic4.Six

open Matrix

abbrev I := Fin 4 ⊕ Fin 4
abbrev Row := I → ℂ
abbrev Block := Matrix I I ℂ

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def rowPair (M : Matrix ι ι ℂ) (r s : ι) (u v : ι → ℂ) : ℂ :=
  ((M.updateRow r u).updateRow s v).det

/-- Reversing the supplied rows negates the determinant. -/
private theorem rowPair_swap (M : Matrix ι ι ℂ) (r s : ι) (rs : r ≠ s) (u v : ι → ℂ) :
    rowPair M r s u v = -rowPair M r s v u := by
  let A := (M.updateRow r v).updateRow s u
  have eq : A.submatrix (Equiv.swap r s) id = (M.updateRow r u).updateRow s v := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq]
    unfold A
    by_cases ir : i = r
    · subst i
      rw [Equiv.swap_apply_left, updateRow_self, updateRow_ne rs, updateRow_self]
    by_cases is : i = s
    · subst i
      rw [Equiv.swap_apply_right, updateRow_ne rs, updateRow_self, updateRow_self]
    rw [Equiv.swap_apply_of_ne_of_ne ir is, updateRow_ne is, updateRow_ne ir,
      updateRow_ne is, updateRow_ne ir]
  unfold rowPair
  rw [← eq, Matrix.det_permute, Equiv.Perm.sign_swap rs]
  simp [A]

/-- If the supplied rows also annihilate the nonzero vector, the
completed matrix has zero determinant. -/
private theorem rowPair_zero_of_kernel (M : Matrix ι ι ℂ) (r s : ι) (rs : r ≠ s) (x : ι → ℂ) (nx : x ≠ 0)
    (mx : ∀ i, i ≠ r → i ≠ s → M i ⬝ᵥ x = 0) (u v : ι → ℂ)
    (ux : u ⬝ᵥ x = 0) (vx : v ⬝ᵥ x = 0) : rowPair M r s u v = 0 := by
  let A := (M.updateRow r u).updateRow s v
  have k : A *ᵥ x = 0 := by
    ext i
    change (M.updateRow r u).updateRow s v i ⬝ᵥ x = 0
    by_cases ir : i = r
    · subst i
      rw [updateRow_ne rs, updateRow_self, ux]
    by_cases is : i = s
    · subst i
      rw [updateRow_self, vx]
    rw [updateRow_ne is, updateRow_ne ir, mx i ir is]
  have z : A.det • x = 0 := by
    rw [← Matrix.one_mulVec x, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, k, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp z).resolve_right nx

/-- The exchange identity follows by contracting Cramer's formula with
the common annihilator. The vector and all three coefficients may vanish. -/
private theorem exchange_rows (M : Matrix ι ι ℂ) (r s : ι) (rs : r ≠ s) (x : ι → ℂ)
    (mx : ∀ i, i ≠ r → i ≠ s → M i ⬝ᵥ x = 0) (u v w : ι → ℂ) :
    (u ⬝ᵥ x) * rowPair M r s v w - (v ⬝ᵥ x) * rowPair M r s u w =
      -(w ⬝ᵥ x) * rowPair M r s u v := by
  let A := (M.updateRow r u).updateRow s v
  have cr : Aᵀ.cramer w r = -rowPair M r s v w := by
    rw [cramer_transpose_apply]
    unfold A
    rw [updateRow_comm _ rs.symm, updateRow_idem]
    exact rowPair_swap M r s rs w v
  have cs : Aᵀ.cramer w s = rowPair M r s u w := by
    rw [cramer_transpose_apply]
    unfold A
    rw [updateRow_idem]
    rfl
  have zero (i : ι) (hi : i ≠ r ∧ i ≠ s) : Aᵀ.cramer w i * (A *ᵥ x) i = 0 := by
    change _ * ((M.updateRow r u).updateRow s v i ⬝ᵥ x) = 0
    rw [updateRow_ne hi.2, updateRow_ne hi.1, mx i hi.1 hi.2, mul_zero]
  have h : Aᵀ.cramer w ⬝ᵥ (A *ᵥ x) = rowPair M r s u v * (w ⬝ᵥ x) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
      Matrix.det_transpose, smul_dotProduct, smul_eq_mul]
    rfl
  have sum : Aᵀ.cramer w r * (A *ᵥ x) r + Aᵀ.cramer w s * (A *ᵥ x) s =
      rowPair M r s u v * (w ⬝ᵥ x) :=
    (Fintype.sum_eq_add r s rs zero).symm.trans h
  have ar : (A *ᵥ x) r = u ⬝ᵥ x := by
    change (M.updateRow r u).updateRow s v r ⬝ᵥ x = _
    rw [updateRow_ne rs, updateRow_self]
  have atS : (A *ᵥ x) s = v ⬝ᵥ x := by
    change (M.updateRow r u).updateRow s v s ⬝ᵥ x = _
    rw [updateRow_self]
  rw [ar, atS, cr, cs] at sum
  linear_combination -sum

end

def pair (M : Block) (r s : I) (u v : Row) : ℂ :=
  ((M.updateRow r u).updateRow s v).det

theorem pair_swap (M : Block) (r s : I) (rs : r ≠ s) (u v : Row) :
    pair M r s u v = -pair M r s v u :=
  rowPair_swap M r s rs u v

theorem pair_zero_of_kernel (M : Block) (r s : I) (rs : r ≠ s) (x : Row) (nx : x ≠ 0)
    (mx : ∀ i, i ≠ r → i ≠ s → M i ⬝ᵥ x = 0) (u v : Row)
    (ux : u ⬝ᵥ x = 0) (vx : v ⬝ᵥ x = 0) : pair M r s u v = 0 :=
  rowPair_zero_of_kernel M r s rs x nx mx u v ux vx

/-- The exchange identity follows by contracting Cramer's formula with
the common annihilator. The vector and all three coefficients may vanish. -/
theorem exchange (M : Block) (r s : I) (rs : r ≠ s) (x : Row)
    (mx : ∀ i, i ≠ r → i ≠ s → M i ⬝ᵥ x = 0) (u v w : Row) :
    (u ⬝ᵥ x) * pair M r s v w - (v ⬝ᵥ x) * pair M r s u w =
      -(w ⬝ᵥ x) * pair M r s u v :=
  exchange_rows M r s rs x mx u v w

end Sic4.Six
