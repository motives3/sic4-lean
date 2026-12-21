import Sic4.StarBalance

/-! The two equations force three neighbors and a positive quartet. -/

noncomputable section
namespace Sic4.Link
open Finset

def live (S : SIC) (a : Label) : Finset Label :=
  (univ.erase a).filter (fun b => weight S a b ≠ 0)

variable {S : SIC} {a b : Label}

theorem mem_live (hb : b ∈ live S a) : a ≠ b ∧ weight S a b ≠ 0 := by
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  exact ⟨(mem_erase.mp hb1).1.symm,hb2⟩

theorem balance.three (h : balance S a) (p : binary S a) : (live S a).card = 3 := by
  have t := h.row p
  have f (i : Label) (hi : i ∈ univ.erase a) :
      weight S a i = if weight S a i ≠ 0 then mass else 0 := by
    split
    · exact p.weight_eq (mem_erase.mp hi).1.symm ‹_›
    · exact not_ne_iff.mp ‹_›
  rw [sum_congr rfl f,← sum_filter,sum_const,nsmul_eq_mul,
    show total = 3 * mass by unfold total mass; ring] at t
  exact_mod_cast mul_right_cancel₀ mass_pos.ne' t

theorem binary.action_eq (p : binary S a) (b : Label) :
    action S a b = (∑ k ∈ (live S a).erase b, peak (x S a b k)) * mass := by
  rw [action,live,← filter_erase,sum_mul,sum_filter]
  refine sum_congr rfl fun k hk => ?_
  have ak := (mem_erase.mp (mem_erase.mp hk).2).1.symm
  by_cases e : weight S a k = 0
  · rw [if_neg (not_not.mpr e),e,mul_zero]
  · rw [if_pos e,p.weight_eq ak e]

theorem balance.standard (h : balance S a) (p : binary S a) : S.IsStandard := by
  refine peak_quartet (A := live S a) (a := a)
    (fun _ hb => (mem_live hb).1) (h.three p) ?_
  intro b hb
  obtain ⟨ab,hb'⟩ := mem_live hb
  have e := h b ab
  rw [p.action_eq,p.weight_eq ab hb'] at e
  apply mul_right_cancel₀ mass_pos.ne'
  linear_combination e

end Sic4.Link
