import Sic4.AnchorMeasureChain

/-! Exact diagonal rows for the blocks with charge 3 and 1. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private theorem dim7 : Pivots.extra 7 = 9 := by decide +kernel

private theorem row7_0 : checked lookup 7 ⟨0,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_1 : checked lookup 7 ⟨1,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_2 : checked lookup 7 ⟨2,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_3 : checked lookup 7 ⟨3,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_4 : checked lookup 7 ⟨4,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_5 : checked lookup 7 ⟨5,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_6 : checked lookup 7 ⟨6,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_7 : checked lookup 7 ⟨7,by rw [dim7]; decide⟩ := by decide +kernel
private theorem row7_8 : checked lookup 7 ⟨8,by rw [dim7]; decide⟩ := by decide +kernel

theorem block7 (i : Fin (Pivots.extra 7)) : checked lookup 7 i := by
  have f (i : Fin 9) : checked lookup 7 (Fin.cast dim7.symm i) := by
    fin_cases i
    · exact row7_0
    · exact row7_1
    · exact row7_2
    · exact row7_3
    · exact row7_4
    · exact row7_5
    · exact row7_6
    · exact row7_7
    · exact row7_8
  exact f (Fin.cast dim7 i)

end Sic4.Anchor.Measure
