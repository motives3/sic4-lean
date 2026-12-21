import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 996673 through 997696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval996672 : Range fixed 996672 128 := verified_hot (by decide +kernel)
private theorem interval996800 : Range fixed 996800 128 := verified_hot (by decide +kernel)
private theorem interval996928 : Range fixed 996928 128 := verified_hot (by decide +kernel)
private theorem interval997056 : Range fixed 997056 128 := verified_hot (by decide +kernel)
private theorem interval997184 : Range fixed 997184 128 := verified_hot (by decide +kernel)
private theorem interval997312 : Range fixed 997312 128 := verified_hot (by decide +kernel)
private theorem interval997440 : Range fixed 997440 128 := verified_hot (by decide +kernel)
private theorem interval997568 : Range fixed 997568 128 := verified_hot (by decide +kernel)

theorem page971 : Range fixed 996672 1024 :=
  (((interval996672.append interval996800).append (interval996928.append interval997056)).append ((interval997184.append interval997312).append (interval997440.append interval997568)))

end Sic4.Anchor.Replay.GraphTrace
