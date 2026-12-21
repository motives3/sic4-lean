import Sic4.AnchorMeasureChain

/-! Exact diagonal rows for the blocks with charge 5 and 0. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private theorem dim11 : Pivots.extra 11 = 4 := by decide +kernel

private theorem row11_0 : checked lookup 11 ⟨0,by rw [dim11]; decide⟩ := by decide +kernel
private theorem row11_1 : checked lookup 11 ⟨1,by rw [dim11]; decide⟩ := by decide +kernel
private theorem row11_2 : checked lookup 11 ⟨2,by rw [dim11]; decide⟩ := by decide +kernel
private theorem row11_3 : checked lookup 11 ⟨3,by rw [dim11]; decide⟩ := by decide +kernel

theorem block11 (i : Fin (Pivots.extra 11)) : checked lookup 11 i := by
  have f (i : Fin 4) : checked lookup 11 (Fin.cast dim11.symm i) := by
    fin_cases i
    · exact row11_0
    · exact row11_1
    · exact row11_2
    · exact row11_3
  exact f (Fin.cast dim11 i)

end Sic4.Anchor.Measure
