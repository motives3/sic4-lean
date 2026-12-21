import Sic4.ReplayGraphPilot
import Sic4.ReplayGraphChunk0000

/-! Consecutive checked intervals through node 3392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem prefix3392_0 : Range fixed 2368 1024 :=
  page0

theorem ready3392 : Ready fixed 3392 :=
  ready2368.append prefix3392_0

#print axioms ready3392

end Sic4.Anchor.Replay.GraphTrace
