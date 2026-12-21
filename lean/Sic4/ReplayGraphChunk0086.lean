import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 90433 through 91456. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval90432 : Range fixed 90432 128 := verified_hot (by decide +kernel)
private theorem interval90560 : Range fixed 90560 128 := verified_hot (by decide +kernel)
private theorem interval90688 : Range fixed 90688 128 := verified_hot (by decide +kernel)
private theorem interval90816 : Range fixed 90816 128 := verified_hot (by decide +kernel)
private theorem interval90944 : Range fixed 90944 128 := verified_hot (by decide +kernel)
private theorem interval91072 : Range fixed 91072 128 := verified_hot (by decide +kernel)
private theorem interval91200 : Range fixed 91200 128 := verified_hot (by decide +kernel)
private theorem interval91328 : Range fixed 91328 128 := verified_hot (by decide +kernel)

theorem page86 : Range fixed 90432 1024 :=
  (((interval90432.append interval90560).append (interval90688.append interval90816)).append ((interval90944.append interval91072).append (interval91200.append interval91328)))

end Sic4.Anchor.Replay.GraphTrace
