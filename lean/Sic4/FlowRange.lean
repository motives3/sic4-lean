import Sic4.FlowMoment

/-! The low-degree assertion has a separate integer certificate.
The complementary range is an open cancellation problem. -/
noncomputable section
namespace Sic4.Flow
open Finset Sic4.SIC
open scoped Classical

def low (S : SIC) : Prop :=
  ∀ B : Finset Label, B.card = 6 → ∀ a ∈ B, ∀ w, small B a w →
    w.length ≤ 6 → moment S B a w = star (moment S B a w)

def high (S : SIC) : Prop :=
  ∀ B : Finset Label, B.card = 6 → ∀ a ∈ B, ∀ w, small B a w →
    7 ≤ w.length → moment S B a w = star (moment S B a w)

theorem split_test (S : SIC) (fs : S.FullSpark4) (base : low S) :
    high S ↔ S.IsStandard := by
  refine ⟨fun h => (real_iff_standard S fs).mp ?_,fun h B sz a ha w sw _ =>
    (real_iff_standard S fs).mpr h B sz a ha w sw⟩
  intro B sz a ha w sw
  rcases Nat.lt_or_ge w.length 7 with e|e
  · exact base B sz a ha w sw (Nat.le_of_lt_succ e)
  · exact h B sz a ha w sw e

theorem outstanding (S : SIC) (fs : S.FullSpark4) (base : low S) (ns : ¬ S.IsStandard) :
    ∃ B : Finset Label, B.card = 6 ∧ Six.determines S B ∧
      ∀ a ∈ B, ∃ w, small B a w ∧ 7 ≤ w.length ∧ w.length ≤ 1155 ∧
        moment S B a w ≠ star (moment S B a w) := by
  obtain ⟨B,h,d,e⟩ := six_witness S fs ns
  refine ⟨B,h,d,fun a ha => ?_⟩
  obtain ⟨w,sw,n⟩ := e a ha
  have neq : moment S B a w ≠ star (moment S B a w) := by
    intro eq
    exact n (by rw [raw_difference S B a w sw,sub_eq_zero.mpr eq,mul_zero])
  exact ⟨w,sw,Nat.lt_of_not_ge (fun le => neq (base B h a ha w sw le)),sw.1,neq⟩

end Sic4.Flow
