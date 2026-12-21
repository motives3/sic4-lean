import Sic4.ReplayQueryCheck
import Sic4.AnchorSegments

/-! All ordered index pairs in the lower triangle of block 11. The
selector symmetry check includes the corresponding upper triangle. -/
namespace Sic4.Anchor.Replay.Queries
open Columns

set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192

private theorem check5 : part (rowOK 11) 5 := by decide +kernel
private theorem check4 : part (rowOK 11) 4 := by decide +kernel
private theorem check3 : part (rowOK 11) 3 := by decide +kernel
private theorem check2 : part (rowOK 11) 2 := by decide +kernel
private theorem check1 : part (rowOK 11) 1 := by decide +kernel
private theorem check0 : part (rowOK 11) 0 := by decide +kernel

theorem block11 (i : Fin (Data.size 11)) : rowOK 11 i := by
  refine all_parts (rowOK 11) ?_ i
  intro j
  fin_cases j
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

end Sic4.Anchor.Replay.Queries
