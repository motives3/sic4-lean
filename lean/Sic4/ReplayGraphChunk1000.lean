import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1026369 through 1027392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1026368 : Range fixed 1026368 128 := verified_hot (by decide +kernel)
private theorem interval1026496 : Range fixed 1026496 128 := verified_hot (by decide +kernel)
private theorem interval1026624 : Range fixed 1026624 128 := verified_hot (by decide +kernel)
private theorem interval1026752 : Range fixed 1026752 128 := verified_hot (by decide +kernel)
private theorem interval1026880 : Range fixed 1026880 128 := verified_hot (by decide +kernel)
private theorem interval1027008 : Range fixed 1027008 128 := verified_hot (by decide +kernel)
private theorem interval1027136 : Range fixed 1027136 128 := verified_hot (by decide +kernel)
private theorem interval1027264 : Range fixed 1027264 128 := verified_hot (by decide +kernel)

theorem page1000 : Range fixed 1026368 1024 :=
  (((interval1026368.append interval1026496).append (interval1026624.append interval1026752)).append ((interval1026880.append interval1027008).append (interval1027136.append interval1027264)))

end Sic4.Anchor.Replay.GraphTrace
