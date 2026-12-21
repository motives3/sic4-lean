import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 386369 through 387392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval386368 : Range fixed 386368 128 := verified_hot (by decide +kernel)
private theorem interval386496 : Range fixed 386496 128 := verified_hot (by decide +kernel)
private theorem interval386624 : Range fixed 386624 128 := verified_hot (by decide +kernel)
private theorem interval386752 : Range fixed 386752 128 := verified_hot (by decide +kernel)
private theorem interval386880 : Range fixed 386880 128 := verified_hot (by decide +kernel)
private theorem interval387008 : Range fixed 387008 128 := verified_hot (by decide +kernel)
private theorem interval387136 : Range fixed 387136 128 := verified_hot (by decide +kernel)
private theorem interval387264 : Range fixed 387264 128 := verified_hot (by decide +kernel)

theorem page375 : Range fixed 386368 1024 :=
  (((interval386368.append interval386496).append (interval386624.append interval386752)).append ((interval386880.append interval387008).append (interval387136.append interval387264)))

end Sic4.Anchor.Replay.GraphTrace
