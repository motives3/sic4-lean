import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 802113 through 803136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval802112 : Range fixed 802112 128 := verified_hot (by decide +kernel)
private theorem interval802240 : Range fixed 802240 128 := verified_hot (by decide +kernel)
private theorem interval802368 : Range fixed 802368 128 := verified_hot (by decide +kernel)
private theorem interval802496 : Range fixed 802496 128 := verified_hot (by decide +kernel)
private theorem interval802624 : Range fixed 802624 128 := verified_hot (by decide +kernel)
private theorem interval802752 : Range fixed 802752 128 := verified_hot (by decide +kernel)
private theorem interval802880 : Range fixed 802880 128 := verified_hot (by decide +kernel)
private theorem interval803008 : Range fixed 803008 128 := verified_hot (by decide +kernel)

theorem page781 : Range fixed 802112 1024 :=
  (((interval802112.append interval802240).append (interval802368.append interval802496)).append ((interval802624.append interval802752).append (interval802880.append interval803008)))

end Sic4.Anchor.Replay.GraphTrace
