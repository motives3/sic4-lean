import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 354625 through 355648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval354624 : Range fixed 354624 128 := verified_hot (by decide +kernel)
private theorem interval354752 : Range fixed 354752 128 := verified_hot (by decide +kernel)
private theorem interval354880 : Range fixed 354880 128 := verified_hot (by decide +kernel)
private theorem interval355008 : Range fixed 355008 128 := verified_hot (by decide +kernel)
private theorem interval355136 : Range fixed 355136 128 := verified_hot (by decide +kernel)
private theorem interval355264 : Range fixed 355264 128 := verified_hot (by decide +kernel)
private theorem interval355392 : Range fixed 355392 128 := verified_hot (by decide +kernel)
private theorem interval355520 : Range fixed 355520 128 := verified_hot (by decide +kernel)

theorem page344 : Range fixed 354624 1024 :=
  (((interval354624.append interval354752).append (interval354880.append interval355008)).append ((interval355136.append interval355264).append (interval355392.append interval355520)))

end Sic4.Anchor.Replay.GraphTrace
