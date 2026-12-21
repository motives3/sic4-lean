import Sic4.AnchorMeasureChain

/-! Exact diagonal rows for the blocks with charge 3 and 2. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private theorem dim8 : Pivots.extra 8 = 1 := by decide +kernel

private theorem row8_0 : checked lookup 8 ⟨0,by rw [dim8]; decide⟩ := by decide +kernel

theorem block8 (i : Fin (Pivots.extra 8)) : checked lookup 8 i := by
  have f (i : Fin 1) : checked lookup 8 (Fin.cast dim8.symm i) := by
    fin_cases i
    · exact row8_0
  exact f (Fin.cast dim8 i)

end Sic4.Anchor.Measure
