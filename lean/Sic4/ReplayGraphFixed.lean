import Sic4.ReplayGraphRange
import Sic4.ReplayRecords

/-! Initial interval of the quotient tape, including dictionary,
one- and two-vertex contractions, digons, loops and short leaves. -/
namespace Sic4.Anchor.Replay.GraphTrace

def fixed : Tape := ⟨Records.dict, Records.nodes, Records.rows⟩

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

theorem first64 : Range fixed 0 64 :=
  verified (by decide +kernel)

theorem first64_ready : Ready fixed 64 := first64.ready

end Sic4.Anchor.Replay.GraphTrace
