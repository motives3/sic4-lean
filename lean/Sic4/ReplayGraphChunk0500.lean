import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 514369 through 515392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval514368 : Range fixed 514368 128 := verified_hot (by decide +kernel)
private theorem interval514496 : Range fixed 514496 128 := verified_hot (by decide +kernel)
private theorem interval514624 : Range fixed 514624 128 := verified_hot (by decide +kernel)
private theorem interval514752 : Range fixed 514752 128 := verified_hot (by decide +kernel)
private theorem interval514880 : Range fixed 514880 128 := verified_hot (by decide +kernel)
private theorem interval515008 : Range fixed 515008 128 := verified_hot (by decide +kernel)
private theorem interval515136 : Range fixed 515136 128 := verified_hot (by decide +kernel)
private theorem interval515264 : Range fixed 515264 128 := verified_hot (by decide +kernel)

theorem page500 : Range fixed 514368 1024 :=
  (((interval514368.append interval514496).append (interval514624.append interval514752)).append ((interval514880.append interval515008).append (interval515136.append interval515264)))

end Sic4.Anchor.Replay.GraphTrace
