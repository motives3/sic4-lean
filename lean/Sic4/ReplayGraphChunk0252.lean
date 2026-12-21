import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 260417 through 261440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval260416 : Range fixed 260416 128 := verified_hot (by decide +kernel)
private theorem interval260544 : Range fixed 260544 128 := verified_hot (by decide +kernel)
private theorem interval260672 : Range fixed 260672 128 := verified_hot (by decide +kernel)
private theorem interval260800 : Range fixed 260800 128 := verified_hot (by decide +kernel)
private theorem interval260928 : Range fixed 260928 128 := verified_hot (by decide +kernel)
private theorem interval261056 : Range fixed 261056 128 := verified_hot (by decide +kernel)
private theorem interval261184 : Range fixed 261184 128 := verified_hot (by decide +kernel)
private theorem interval261312 : Range fixed 261312 128 := verified_hot (by decide +kernel)

theorem page252 : Range fixed 260416 1024 :=
  (((interval260416.append interval260544).append (interval260672.append interval260800)).append ((interval260928.append interval261056).append (interval261184.append interval261312)))

end Sic4.Anchor.Replay.GraphTrace
