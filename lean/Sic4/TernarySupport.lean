import Sic4.TernaryWord

/-! Allowed labels for a moment evaluation. -/
namespace Sic4.SIC

def LivesOn (A : Finset Label) (w : List Letter) : Prop :=
  ∀ e ∈ w, e.1 ∈ A ∧ e.2 ∈ A

@[simp] theorem livesOn_cons {A : Finset Label} {e : Letter} {w : List Letter} :
    LivesOn A (e :: w) ↔ (e.1 ∈ A ∧ e.2 ∈ A) ∧ LivesOn A w := by
  simp [LivesOn]

theorem LivesOn.mono {A B : Finset Label} {w : List Letter} (h : LivesOn A w)
    (sub : A ⊆ B) : LivesOn B w :=
  fun l hl => ⟨sub (h l hl).1,sub (h l hl).2⟩

end Sic4.SIC
