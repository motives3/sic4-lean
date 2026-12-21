import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

#time theorem query32to96 : Holds checkQuery 32 96 :=
  Span.holds (by decide +kernel)

end Sic4.Anchor.Replay.Roots
