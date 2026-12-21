import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 434497 through 435520. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval434496 : Range fixed 434496 128 := verified_hot (by decide +kernel)
private theorem interval434624 : Range fixed 434624 128 := verified_hot (by decide +kernel)
private theorem interval434752 : Range fixed 434752 128 := verified_hot (by decide +kernel)
private theorem interval434880 : Range fixed 434880 128 := verified_hot (by decide +kernel)
private theorem interval435008 : Range fixed 435008 128 := verified_hot (by decide +kernel)
private theorem interval435136 : Range fixed 435136 128 := verified_hot (by decide +kernel)
private theorem interval435264 : Range fixed 435264 128 := verified_hot (by decide +kernel)
private theorem interval435392 : Range fixed 435392 128 := verified_hot (by decide +kernel)

theorem page422 : Range fixed 434496 1024 :=
  (((interval434496.append interval434624).append (interval434752.append interval434880)).append ((interval435008.append interval435136).append (interval435264.append interval435392)))

end Sic4.Anchor.Replay.GraphTrace
