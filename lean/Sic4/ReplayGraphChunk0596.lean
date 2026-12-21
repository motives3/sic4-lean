import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 612673 through 613696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval612672 : Range fixed 612672 128 := verified_hot (by decide +kernel)
private theorem interval612800 : Range fixed 612800 128 := verified_hot (by decide +kernel)
private theorem interval612928 : Range fixed 612928 128 := verified_hot (by decide +kernel)
private theorem interval613056 : Range fixed 613056 128 := verified_hot (by decide +kernel)
private theorem interval613184 : Range fixed 613184 128 := verified_hot (by decide +kernel)
private theorem interval613312 : Range fixed 613312 128 := verified_hot (by decide +kernel)
private theorem interval613440 : Range fixed 613440 128 := verified_hot (by decide +kernel)
private theorem interval613568 : Range fixed 613568 128 := verified_hot (by decide +kernel)

theorem page596 : Range fixed 612672 1024 :=
  (((interval612672.append interval612800).append (interval612928.append interval613056)).append ((interval613184.append interval613312).append (interval613440.append interval613568)))

end Sic4.Anchor.Replay.GraphTrace
