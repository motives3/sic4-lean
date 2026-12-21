import Sic4.ReplayQueryPart

/-! All ordered index pairs in the lower triangle of block 4. The
selector symmetry check includes the corresponding upper triangle. -/
namespace Sic4.Anchor.Replay.Queries

set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192

private theorem check30 : band 4 4 30 (by decide) := by decide +kernel
private theorem check29 : band 4 4 29 (by decide) := by decide +kernel
private theorem check28 : band 4 4 28 (by decide) := by decide +kernel
private theorem check27 : band 4 4 27 (by decide) := by decide +kernel
private theorem check26 : band 4 4 26 (by decide) := by decide +kernel
private theorem check25 : band 4 4 25 (by decide) := by decide +kernel
private theorem check24 : band 4 4 24 (by decide) := by decide +kernel
private theorem check23 : band 4 4 23 (by decide) := by decide +kernel
private theorem check22 : band 4 4 22 (by decide) := by decide +kernel
private theorem check21 : band 4 4 21 (by decide) := by decide +kernel
private theorem check20 : band 4 4 20 (by decide) := by decide +kernel
private theorem check19 : band 4 4 19 (by decide) := by decide +kernel
private theorem check18 : band 4 4 18 (by decide) := by decide +kernel
private theorem check17 : band 4 4 17 (by decide) := by decide +kernel
private theorem check16 : band 4 4 16 (by decide) := by decide +kernel
private theorem check15 : band 4 4 15 (by decide) := by decide +kernel
private theorem check14 : band 4 4 14 (by decide) := by decide +kernel
private theorem check13 : band 4 4 13 (by decide) := by decide +kernel
private theorem check12 : band 4 4 12 (by decide) := by decide +kernel
private theorem check11 : band 4 4 11 (by decide) := by decide +kernel
private theorem check10 : band 4 4 10 (by decide) := by decide +kernel
private theorem check9 : band 4 4 9 (by decide) := by decide +kernel
private theorem check8 : band 4 4 8 (by decide) := by decide +kernel
private theorem check7 : band 4 4 7 (by decide) := by decide +kernel
private theorem check6 : band 4 4 6 (by decide) := by decide +kernel
private theorem check5 : band 4 4 5 (by decide) := by decide +kernel
private theorem check4 : band 4 4 4 (by decide) := by decide +kernel
private theorem check3 : band 4 4 3 (by decide) := by decide +kernel
private theorem check2 : band 4 4 2 (by decide) := by decide +kernel
private theorem check1 : band 4 4 1 (by decide) := by decide +kernel
private theorem check0 : band 4 4 0 (by decide) := by decide +kernel

theorem block4 (i : Fin (Data.size 4)) : rowOK 4 i := by
  refine all_bands i 4 31 (by decide) (by decide +kernel) ?_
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
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30

end Sic4.Anchor.Replay.Queries
