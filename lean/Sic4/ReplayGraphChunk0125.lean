import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 130369 through 131392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval130368 : Range fixed 130368 128 := verified_hot (by decide +kernel)
private theorem interval130496 : Range fixed 130496 128 := verified_hot (by decide +kernel)
private theorem interval130624 : Range fixed 130624 128 := verified_hot (by decide +kernel)
private theorem interval130752 : Range fixed 130752 128 := verified_hot (by decide +kernel)
private theorem interval130880 : Range fixed 130880 128 := verified_hot (by decide +kernel)
private theorem interval131008 : Range fixed 131008 128 := verified_hot (by decide +kernel)
private theorem interval131136 : Range fixed 131136 128 := verified_hot (by decide +kernel)
private theorem interval131264 : Range fixed 131264 128 := verified_hot (by decide +kernel)

theorem page125 : Range fixed 130368 1024 :=
  (((interval130368.append interval130496).append (interval130624.append interval130752)).append ((interval130880.append interval131008).append (interval131136.append interval131264)))

end Sic4.Anchor.Replay.GraphTrace
