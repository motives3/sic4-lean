import Sic4.FiveRow
import Sic4.SixCompare

/-! A mixed cubic together with five fixed measurements. -/
noncomputable section
namespace Sic4.Five
open Sic4.Six Matrix Finset
open scoped Matrix

abbrev Coord := Fin 4
abbrev Pencil := Coord → Mat

def k : I := Sum.inl 1
theorem kr : k ≠ r := by decide
theorem ks : k ≠ s := by decide

def eqs (A : Forms) (x : Vec) : Prop :=
  ∀ i, i ≠ r → i ≠ s → i ≠ k → star x ⬝ᵥ (A i *ᵥ x) = 0

def insertM (A : Forms) (M : Mat) : Forms := Function.update A k M
def coord (j : Coord) : Vec := Pi.single j 1
def atVec (N : Pencil) (z : Vec) : Mat := ∑ j, z j • N j
def pol (N : Pencil) (x : Vec) : Vec := fun j => star x ⬝ᵥ (N j *ᵥ x)
def value (N : Pencil) (x : Vec) : ℂ := pol N x ⬝ᵥ x
def jet (A : Forms) (N : Pencil) (x : Vec) : ℂ :=
  let B := insertM A (atVec N x)
  borderAt B k x x (star x) (block B x x k + left (pol N x))

def fits (A : Forms) (N : Pencil) (S T : SIC) : Prop :=
  ∀ i ∈ (S.common T)ᶜ, eqs A (S.v i) ∧ value N (S.v i) = 0

theorem coord_dot (j : Coord) (x : Vec) : coord j ⬝ᵥ x = x j := by
  rw [coord,single_dotProduct,one_mul]

theorem pol_dot (A : Forms) (N : Pencil) (x z : Vec) :
    pol N x ⬝ᵥ z = star x ⬝ᵥ (insertM A (atVec N z) k *ᵥ x) := by
  simp only [insertM,Function.update_self,atVec,Matrix.sum_mulVec,smul_mulVec,
     dotProduct_sum,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (pol N x)]
  rfl

theorem root_insert (A : Forms) (N : Pencil) (x : Vec) (h : eqs A x)
    (hx : value N x = 0) : root (insertM A (atVec N x)) x := by
  intro i ir is'
  by_cases ik : i = k
  · subst i
    rw [← pol_dot]
    exact hx
  rw [insertM,Function.update_of_ne ik]
  exact h i ir is' ik

theorem border_change (A : Forms) (M : Mat) (x z a : Vec) (v : Row) :
    borderAt (insertM A M) k x z a v = borderAt A k x z a v := by
  have E : (block (insertM A M) x z).updateRow k v = (block A x z).updateRow k v := by
    ext i j
    by_cases h : i = k
    · subst i; rw [updateRow_self,updateRow_self]
    rw [updateRow_ne h, updateRow_ne h]
    simp only [block,of_apply,insertM,Function.update_of_ne h]
  rw [borderAt,borderAt,E]

theorem border_copy (A : Forms) (M : Mat) (x z a : Vec) :
    border (insertM A M) x z a =
    borderAt A k x z a (block (insertM A M) x z k) := by
  rw [← border_change A M, borderAt, updateRow_eq_self, border]

theorem at_row (A : Forms) (N : Pencil) (x z y : Vec) :
    block (insertM A (atVec N y)) x z k =
    ∑ j, y j • block (insertM A (N j)) x z k := by
  funext i
  cases i <;>
    simp [block, insertM, atVec, Finset.sum_apply, vecMul_sum,Matrix.sum_mulVec,
      vecMul_smul,smul_mulVec]

theorem border_sum (A : Forms) (N : Pencil) (x z a y : Vec) :
    border (insertM A (atVec N y)) x z a =
    ∑ j, y j * border (insertM A (N j)) x z a := by
  obtain ⟨L,h⟩ := row_linear A k kr ks x z a
  simp only [border_copy,h,at_row A N x z y,map_sum,map_smul,smul_eq_mul]

theorem row_pol (A : Forms) (N : Pencil) (x z a : Vec) (hx : eqs A x) :
    borderAt A k x z a (left (pol N x)) =
    ∑ j, (x j * border (insertM A (N j)) x z a -
      (a ⬝ᵥ x) * border (insertM A (N j)) x z (coord j)) := by
  obtain ⟨L,h⟩ := row_linear A k kr ks x z a
  have decomp : left (pol N x) = ∑ j, pol N x j • left (coord j) := by
    funext l
    cases l <;> simp [Finset.sum_apply,left,coord,Pi.single_apply]
  rw [h,decomp,map_sum]
  refine sum_congr rfl fun j _ => ?_
  have e := row_swap (insertM A (N j)) k kr ks x z a (coord j) (by
    intro i ir is' ik
    rw [insertM,Function.update_of_ne ik]
    exact hx i ir is' ik)
  rw [coord_dot, border_change] at e
  rw [map_smul,smul_eq_mul,← h, ← e]
  simp [insertM,pol]

end Sic4.Five
