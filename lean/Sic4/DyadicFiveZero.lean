import Sic4.DyadicFiveWedge
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The case of a zero first divided matrix on five labels. -/
namespace Sic4.Dyadic
open Finset Matrix

variable {F : Type} [Field F]

/-- Restrict the bilinear form to the kernel of the border by subtracting
the indicated multiples of the marked coordinate on both sides. -/
private def restrictedEntry (M : Fin 5 → Fin 5 → F) (z : Fin 5 → F)
    (s i j : Fin 5) : F :=
  M i j - z i * M s j - M i s * z j + z i * M s s * z j

set_option maxHeartbeats 1000000 in
private theorem border_minor (M : Fin 5 → Fin 5 → F) (z : Fin 5 → F)
    (s : Fin 5) (zs : z s = 1) (i j k l : Fin 5) :
    (!![M s s, M s k, M s l, z s;
        M i s, M i k, M i l, z i;
        M j s, M j k, M j l, z j;
        z s, z k, z l, (0 : F)]).det =
      restrictedEntry M z s i l * restrictedEntry M z s j k -
      restrictedEntry M z s i k * restrictedEntry M z s j l := by
  rw [zs, det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, submatrix_apply, Fin.succAbove, restrictedEntry]
  ring

private theorem factor_restriction (M : Fin 5 → Fin 5 → F) (z : Fin 5 → F)
    (s : Fin 5) (zs : z s = 1)
    (border : ∀ i j k l, (!![M s s, M s k, M s l, z s;
      M i s, M i k, M i l, z i; M j s, M j k, M j l, z j; z s, z k, z l, (0 : F)]).det = 0) :
    ∃ p a b d : Fin 5 → F, ∀ i j, M i j = p i * a j + z i * b j + d i * z j := by
  let N := restrictedEntry M z s
  have fac : ∃ p a : Fin 5 → F, ∀ i j, N i j = p i * a j := by
    by_cases zero : ∀ i j, N i j = 0
    · exact ⟨0, 0, by intro i j; simp [zero]⟩
    push_neg at zero
    obtain ⟨r, c, nz⟩ := zero
    refine ⟨fun i => N i c, fun j => N r j / N r c, ?_⟩
    intro i j
    have e := border i r c j
    rw [border_minor M z s zs, sub_eq_zero] at e
    change N i j = N i c * (N r j / N r c)
    rw [← mul_div_assoc, eq_div_iff nz]
    exact e
  obtain ⟨p, a, h⟩ := fac
  refine ⟨p, a, fun j => M s j - M s s * z j, fun i => M i s, ?_⟩
  intro i j
  have e := h i j
  unfold N restrictedEntry at e
  linear_combination e

variable [CharP F 2]

/-- Five diagonal ones and ten unordered pairs of sum one have total one. -/
private theorem entries_total (M : Fin 5 → Fin 5 → F)
    (diag : ∀ i, M i i = 1) (off : ∀ i j, i ≠ j → M i j + M j i = 1) :
    (∑ i, ∑ j, M i j) = 1 := by
  simp [Fin.sum_univ_succ, diag]
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination
    off 0 1 (by decide) + off 0 2 (by decide) + off 0 3 (by decide) + off 0 4 (by decide) +
    off 1 2 (by decide) + off 1 3 (by decide) + off 1 4 (by decide) +
    off 2 3 (by decide) + off 2 4 (by decide) + off 3 4 (by decide) + 7 * two

/-- A bordered first divided block on five labels cannot have all its
marked four-minors zero when the undivided first residue is zero. -/
theorem five_zero (M : Fin 5 → Fin 5 → F) (z : Fin 5 → F)
    (s : Fin 5) (zs : z s = 1) (diag : ∀ i, M i i = 1)
    (off : ∀ i j, i ≠ j → M i j + M j i = 1)
    (border : ∀ i j k l, (!![M s s, M s k, M s l, z s;
      M i s, M i k, M i l, z i; M j s, M j k, M j l, z j; z s, z k, z l, (0 : F)]).det = 0) :
    False := by
  obtain ⟨p, a, b, d, form⟩ := factor_restriction M z s zs border
  have wedge := five_wedge p z a (fun i => b i + d i) (by
    intro i j
    have e : M i j + M j i = if i = j then 0 else 1 := by
      by_cases h : i = j
      · rw [h, if_pos rfl, CharTwo.add_self_eq_zero]
      · rw [if_neg h, off i j h]
    rw [← e, form i j, form j i]
    ring)
  have total : (∑ i, ∑ j, M i j) = 0 := by
    simp only [form, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      wedge.1, wedge.2.1, mul_zero, zero_mul, add_zero]
  exact one_ne_zero ((entries_total M diag off).symm.trans total)

end Sic4.Dyadic
