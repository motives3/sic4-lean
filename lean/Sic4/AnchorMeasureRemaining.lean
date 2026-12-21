import Sic4.AnchorMeasureColumn0
import Sic4.AnchorMeasureBlock7
import Sic4.AnchorMeasureBlock8
import Sic4.AnchorMeasureBlock9
import Sic4.AnchorMeasureBlock10
import Sic4.AnchorMeasureBlock11

/-! Explicitly isolate the columns still required for the lower charges. -/
namespace Sic4.Anchor.Measure
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def Remaining : Prop :=
  ∀ b : Fin 12, b.val < 7 → ∀ i : Fin (Pivots.extra b),
    b.val + i.val ≠ 0 → checked lookup b i

theorem all_columns (h : Remaining) (b : Fin 12) (i : Fin (Pivots.extra b)) :
    checked lookup b i := by
  by_cases small : b.val < 7
  · by_cases atStart : b.val + i.val = 0
    · have eq : b = 0 := Fin.ext (by change b.val = 0; omega)
      subst b
      have id0 : i = ⟨0,by decide +kernel⟩ := Fin.ext (by change i.val = 0; omega)
      rw [id0]
      exact column0_0
    exact h b small i atStart
  revert i
  have large : b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
  rcases large with rfl | rfl | rfl | rfl | rfl
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11

theorem standard (g : Slots.Reduction) (h : Remaining) (S : SIC) :
    S.IsStandard :=
  classify g (all_columns h) S

end Sic4.Anchor.Measure
