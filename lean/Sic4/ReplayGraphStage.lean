import Sic4.ReplayGraphFixed
import Sic4.ReplayGraphFast

/-! Initial 576 verified graph transitions. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

#time theorem stageA : Range fixed 64 256 := verified (by decide +kernel)

#time theorem stageB : Range fixed 320 256 := verified_fast (by decide +kernel)

theorem ready576 : Ready fixed 576 := (first64_ready.append stageA).append stageB

end Sic4.Anchor.Replay.GraphTrace
