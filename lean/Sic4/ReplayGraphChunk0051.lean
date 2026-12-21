import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 54593 through 55616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval54592 : Range fixed 54592 128 := verified_hot (by decide +kernel)
private theorem interval54720 : Range fixed 54720 128 := verified_hot (by decide +kernel)
private theorem interval54848 : Range fixed 54848 128 := verified_hot (by decide +kernel)
private theorem interval54976 : Range fixed 54976 128 := verified_hot (by decide +kernel)
private theorem interval55104 : Range fixed 55104 128 := verified_hot (by decide +kernel)
private theorem interval55232 : Range fixed 55232 128 := verified_hot (by decide +kernel)
private theorem interval55360 : Range fixed 55360 128 := verified_hot (by decide +kernel)
private theorem interval55488 : Range fixed 55488 128 := verified_hot (by decide +kernel)

theorem page51 : Range fixed 54592 1024 :=
  (((interval54592.append interval54720).append (interval54848.append interval54976)).append ((interval55104.append interval55232).append (interval55360.append interval55488)))

end Sic4.Anchor.Replay.GraphTrace
