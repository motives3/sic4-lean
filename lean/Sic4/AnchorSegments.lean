import Sic4.AnchorColumnTest

/-! Splitting checks over the columns keeps the reduction cache local
to each small group. The last group need not be full. -/
namespace Sic4.Anchor.Columns

variable {n : ℕ}

def part (P : Fin n → Prop) (j : ℕ) : Prop :=
  ∀ k : Fin 8, if h : j*8+k.val < n then P ⟨j*8+k.val,h⟩ else True

instance (P : Fin n → Prop) [DecidablePred P] (j : ℕ) : Decidable (part P j) := by
  unfold part
  infer_instance

theorem all_parts (P : Fin n → Prop) (pass : ∀ j : Fin ((n+7)/8), part P j.val) (i : Fin n) :
    P i := by
  have t := pass ⟨i.val / 8,by omega⟩ ⟨i.val % 8,by omega⟩
  have e : i.val / 8 * 8 + i.val % 8 = i.val := by omega
  simp only [e, i.isLt, dite_true, Fin.eta] at t
  exact t

end Sic4.Anchor.Columns
