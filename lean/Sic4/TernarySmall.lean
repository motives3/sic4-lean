import Sic4.TernaryRename
import Sic4.TernarySupport

/-! On at most two labels away from the mark, reversing every interior
edge is a single relabelling. An odd functional therefore vanishes. -/

namespace Sic4.SIC
open Finset

/-- Every sparse word with nonzero odd moment needs at least four labels,
including the mark. -/
theorem OddMoments.small {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) {A : Finset Label} (root : a ∈ A)
    {w : List Letter} (base : LivesOn A w) (sp : SparseWord a w)
    (nz : g w ≠ 0) : 4 ≤ A.card := by
  by_contra! small
  have interior (x y : Label) (e : (x,y) ∈ w) :
      x ∈ A.erase a ∧ y ∈ A.erase a ∧ x ≠ y := by
    have pos := (List.count_pos_iff.mpr e).trans_le (sp.1.2.1 (x,y))
    have avoid : ¬ (x = a ∨ y = a ∨ x = y) := by
      intro bad
      rw [halfBound, if_pos bad] at pos
      exact Nat.lt_irrefl _ pos
    obtain ⟨xa,ya,xy⟩ := (show x ≠ a ∧ y ≠ a ∧ x ≠ y by simpa using avoid)
    exact ⟨mem_erase.mpr ⟨xa,(base _ e).1⟩,mem_erase.mpr ⟨ya,(base _ e).2⟩,xy⟩
  have rev : g (w.map (reverseLetter a)) = g w := by
    cases w with
    | nil => rfl
    | cons l u =>
      obtain ⟨i,j⟩ := l
      obtain ⟨hi,hj,ij⟩ := interior i j (by simp)
      have all : ({i,j} : Finset Label) = A.erase a := by
        apply eq_of_subset_of_card_le
        · simp [insert_subset_iff,hi,hj]
        · rw [card_erase_of_mem root, card_pair ij]
          omega
      have fixed : Equiv.swap i j a = a :=
        Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm
      refine Eq.trans ?_ (h.rename _ fixed _)
      unfold renameWord
      apply congrArg g
      apply List.map_congr_left
      rintro ⟨x,y⟩ e
      obtain ⟨hx,hy,xy⟩ := interior x y e
      have xa := (mem_erase.mp hx).1
      have ya := (mem_erase.mp hy).1
      rw [← all] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      simp only [reverseLetter,xa,ya,or_self,if_false,Prod.swap_prod_mk]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all only
        [ne_eq,not_true_eq_false,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have neg := h.2.1 w
  rw [rev] at neg
  exact nz ((show ∀ x : ZMod 3, x = -x → x = 0 by decide) _ neg)

end Sic4.SIC
