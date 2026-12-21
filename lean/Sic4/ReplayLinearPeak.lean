import Sic4.ReplayLinearCheck

namespace Sic4.Anchor.Replay.Linear
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

theorem peak : Span test 11656 11657 := by decide +kernel

end Sic4.Anchor.Replay.Linear
