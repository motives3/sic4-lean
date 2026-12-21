import Sic4.ReplayMinors
import Sic4.ReplayGraphFixed

namespace Sic4.Anchor.Replay.Roots
set_option Elab.async false
set_option maxHeartbeats 56000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem initial : startCheck GraphTrace.fixed 0 := by decide +kernel

end Sic4.Anchor.Replay.Roots
