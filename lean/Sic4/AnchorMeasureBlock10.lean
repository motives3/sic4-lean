import Sic4.AnchorMeasureChain

/-! Exact diagonal rows for the blocks with charge 4 and 1. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private theorem dim10 : Pivots.extra 10 = 3 := by decide +kernel

private theorem row10_0 : checked lookup 10 ⟨0,by rw [dim10]; decide⟩ := by decide +kernel
private theorem row10_1 : checked lookup 10 ⟨1,by rw [dim10]; decide⟩ := by decide +kernel
private theorem row10_2 : checked lookup 10 ⟨2,by rw [dim10]; decide⟩ := by decide +kernel

theorem block10 (i : Fin (Pivots.extra 10)) : checked lookup 10 i := by
  have f (i : Fin 3) : checked lookup 10 (Fin.cast dim10.symm i) := by
    fin_cases i
    · exact row10_0
    · exact row10_1
    · exact row10_2
  exact f (Fin.cast dim10 i)

end Sic4.Anchor.Measure
