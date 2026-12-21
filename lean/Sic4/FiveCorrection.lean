import Sic4.FiveQuartic
import Sic4.FiveKernel

/-! A row correction turns the quartic into a sum supported at the
solution being tested. The cancellation uses both residual lists. -/
noncomputable section
namespace Sic4.Five
open Sic4.Six Matrix Finset
open scoped Matrix

def corrected (A : Forms) (N : Pencil) (a z x : Vec) : ℂ :=
  let B := insertM A (atVec N z)
  (a ⬝ᵥ x) * borderAt B k x z a
    ((a ⬝ᵥ x) • block B x z k + (a ⬝ᵥ z) • left (pol N x))

theorem correction (A : Forms) (N : Pencil) (a z x : Vec) (h : eqs A x) :
    corrected A N a z x = ∑ j, (z j * term (insertM A (N j)) a a a z x +
      (a ⬝ᵥ z) * term (insertM A (N j)) a (coord j) a z x -
      (a ⬝ᵥ z) * term (insertM A (N j)) (coord j) a a z x) := by
  obtain ⟨L,hl⟩ := row_linear A k kr ks x z a
  unfold corrected
  dsimp only
  rw [border_change,hl,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← hl,← hl,← border_copy,border_sum,row_pol A N x z a h]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [term,coord_dot]
  ring

theorem corrected_sum (A : Forms) (N : Pencil) (S T : SIC) (hs : fits A N S T)
    (ht : fits A N T S) (a z : Vec) :
    quart A N S T a a a z =
      (∑ i ∈ (S.common T)ᶜ, corrected A N a z (S.v i)) -
      ∑ i ∈ (T.common S)ᶜ, corrected A N a z (T.v i) := by
  have one (U V : SIC) (h : fits A N U V) :
      ∑ i ∈ (U.common V)ᶜ, corrected A N a z (U.v i) =
      ∑ j, (z j * total (insertM A (N j)) U V a a a z +
        (a ⬝ᵥ z) * total (insertM A (N j)) U V a (coord j) a z -
        (a ⬝ᵥ z) * total (insertM A (N j)) U V (coord j) a a z) := by
    unfold total
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => correction A N a z _ (h i hi).1
  rw [one S T hs,one T S ht,← sum_sub_distrib,quart,weighted,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have eq := delta_scale (insertM A (N j)) S T (coord j) a a a z
  rw [coord_dot] at eq
  unfold delta at *
  linear_combination -eq

theorem corrected_diag (A : Forms) (N : Pencil) (x : Vec)
    (ux : overlap x x = 1) :
    corrected A N (star x) x x = jet A N x := by
  unfold overlap at ux
  simp only [corrected,jet,ux,one_mul,one_smul]

theorem corrected_off (A : Forms) (N : Pencil) (a z x : Vec)
    (hz : eqs A z) (vz : value N z = 0) (hx : eqs A x) (vx : value N x = 0)
    (ux : overlap x x = 1) (uz : overlap z z = 1)
    (ne : vecMulVec x (star x) ≠ vecMulVec z (star z)) : corrected A N a z x = 0 := by
  have e := killed (insertM A (atVec N z)) k kr ks x z a (pol N x) (by
    intro i ir is' ik
    rw [insertM,Function.update_of_ne ik]
    exact hx i ir is' ik) (root_insert A N z hz vz) ux uz ne vx (pol_dot A N x z)
  exact mul_eq_zero_of_right _ e

end Sic4.Five
