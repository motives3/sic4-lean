import Sic4.StarSuffices
import Sic4.StarWalsh

/-! A recognition theorem at any single mark, using only degree-six equations. -/

noncomputable section
namespace Sic4.Link
open Finset

variable {S T : SIC} {a b : Label}

theorem action_transfer {σ : Equiv.Perm Label} (e : S.EquivalentVia T σ) (a b : Label) :
    action S a b = action T (σ a) (σ b) := by
  refine sum_bij' (fun k _ => σ k) (fun k _ => σ.symm k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simpa [away] using hk
  · intro k hk
    simp [away] at hk ⊢
    exact ⟨fun u => hk.1 (by rw [← u]; simp),fun u => hk.2 (by rw [← u]; simp)⟩
  · intro k _
    exact σ.symm_apply_apply k
  · intro k _
    exact σ.apply_symm_apply k
  · intro k _
    rw [transfer e,weight_transfer e]

theorem binary_of_standard (h : S.IsStandard) (a : Label) : binary S a := by
  obtain ⟨σ,e⟩ := h
  intro b ab
  rw [weight_transfer e,weight_standard _ _ (σ.injective.ne ab),mass]
  split <;> ring

theorem balance_of_standard (h : S.IsStandard) (a : Label) : balance S a := by
  obtain ⟨σ,e⟩ := h
  intro b ab
  rw [action_transfer e,weight_transfer e,peak_top]
  exact standard_peak _ _ (σ.injective.ne ab)

/-- The mark may be chosen in advance. No extra conditions are imposed on the SIC. -/
theorem one_mark_iff (S : SIC) (a : Label) :
    binary S a ∧ balance S a ↔ S.IsStandard :=
  ⟨fun h => h.2.standard h.1,fun h => ⟨binary_of_standard h a,balance_of_standard h a⟩⟩

/-- Any counterexample would fail at every mark, possibly on different edges. -/
theorem failing_edge (h : ¬ S.IsStandard) (a : Label) :
    ∃ b, a ≠ b ∧
      (weight S a b * (weight S a b - mass) ≠ 0 ∨
       action S a b ≠ (2 * peak 1 - slope) * weight S a b + slope * mass) := by
  by_contra! no
  exact h ((one_mark_iff S a).mp
    ⟨fun b ab => (no b ab).1,fun b ab => (no b ab).2⟩)

end Sic4.Link
