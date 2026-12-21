import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 38209 through 39232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval38208 : Range fixed 38208 128 := verified_hot (by decide +kernel)
private theorem interval38336 : Range fixed 38336 128 := verified_hot (by decide +kernel)
private theorem interval38464 : Range fixed 38464 128 := verified_hot (by decide +kernel)
private theorem interval38592 : Range fixed 38592 128 := verified_hot (by decide +kernel)
private theorem interval38720 : Range fixed 38720 128 := verified_hot (by decide +kernel)
private theorem interval38848 : Range fixed 38848 128 := verified_hot (by decide +kernel)
private theorem interval38976 : Range fixed 38976 128 := verified_hot (by decide +kernel)
private theorem interval39104 : Range fixed 39104 128 := verified_hot (by decide +kernel)

theorem page35 : Range fixed 38208 1024 :=
  (((interval38208.append interval38336).append (interval38464.append interval38592)).append ((interval38720.append interval38848).append (interval38976.append interval39104)))

end Sic4.Anchor.Replay.GraphTrace
