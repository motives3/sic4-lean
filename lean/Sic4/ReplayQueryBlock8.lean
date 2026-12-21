import Sic4.ReplayQueryPart

/-! All ordered index pairs in the lower triangle of block 8. The
selector symmetry check includes the corresponding upper triangle. -/
namespace Sic4.Anchor.Replay.Queries

set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192

private theorem check9 : band 8 6 9 (by decide) := by decide +kernel
private theorem check8 : band 8 6 8 (by decide) := by decide +kernel
private theorem check7 : band 8 6 7 (by decide) := by decide +kernel
private theorem check6 : band 8 6 6 (by decide) := by decide +kernel
private theorem check5 : band 8 6 5 (by decide) := by decide +kernel
private theorem check4 : band 8 6 4 (by decide) := by decide +kernel
private theorem check3 : band 8 6 3 (by decide) := by decide +kernel
private theorem check2 : band 8 6 2 (by decide) := by decide +kernel
private theorem check1 : band 8 6 1 (by decide) := by decide +kernel
private theorem check0 : band 8 6 0 (by decide) := by decide +kernel

theorem block8 (i : Fin (Data.size 8)) : rowOK 8 i := by
  refine all_bands i 6 10 (by decide) (by decide +kernel) ?_
  intro j
  fin_cases j
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9

end Sic4.Anchor.Replay.Queries
