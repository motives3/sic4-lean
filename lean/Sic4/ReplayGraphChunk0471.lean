import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 484673 through 485696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval484672 : Range fixed 484672 128 := verified_hot (by decide +kernel)
private theorem interval484800 : Range fixed 484800 128 := verified_hot (by decide +kernel)
private theorem interval484928 : Range fixed 484928 128 := verified_hot (by decide +kernel)
private theorem interval485056 : Range fixed 485056 128 := verified_hot (by decide +kernel)
private theorem interval485184 : Range fixed 485184 128 := verified_hot (by decide +kernel)
private theorem interval485312 : Range fixed 485312 128 := verified_hot (by decide +kernel)
private theorem interval485440 : Range fixed 485440 128 := verified_hot (by decide +kernel)
private theorem interval485568 : Range fixed 485568 128 := verified_hot (by decide +kernel)

theorem page471 : Range fixed 484672 1024 :=
  (((interval484672.append interval484800).append (interval484928.append interval485056)).append ((interval485184.append interval485312).append (interval485440.append interval485568)))

end Sic4.Anchor.Replay.GraphTrace
