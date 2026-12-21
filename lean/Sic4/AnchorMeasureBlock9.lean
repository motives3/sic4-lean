import Sic4.AnchorMeasureChain

/-! Exact diagonal rows for the blocks with charge 4 and 0. -/
namespace Sic4.Anchor.Measure
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

private theorem dim9 : Pivots.extra 9 = 10 := by decide +kernel

private theorem row9_0 : checked lookup 9 ⟨0,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_1 : checked lookup 9 ⟨1,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_2 : checked lookup 9 ⟨2,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_3 : checked lookup 9 ⟨3,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_4 : checked lookup 9 ⟨4,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_5 : checked lookup 9 ⟨5,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_6 : checked lookup 9 ⟨6,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_7 : checked lookup 9 ⟨7,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_8 : checked lookup 9 ⟨8,by rw [dim9]; decide⟩ := by decide +kernel
private theorem row9_9 : checked lookup 9 ⟨9,by rw [dim9]; decide⟩ := by decide +kernel

theorem block9 (i : Fin (Pivots.extra 9)) : checked lookup 9 i := by
  have f (i : Fin 10) : checked lookup 9 (Fin.cast dim9.symm i) := by
    fin_cases i
    · exact row9_0
    · exact row9_1
    · exact row9_2
    · exact row9_3
    · exact row9_4
    · exact row9_5
    · exact row9_6
    · exact row9_7
    · exact row9_8
    · exact row9_9
  exact f (Fin.cast dim9 i)

end Sic4.Anchor.Measure
