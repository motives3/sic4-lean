import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 579905 through 580928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval579904 : Range fixed 579904 128 := verified_hot (by decide +kernel)
private theorem interval580032 : Range fixed 580032 128 := verified_hot (by decide +kernel)
private theorem interval580160 : Range fixed 580160 128 := verified_hot (by decide +kernel)
private theorem interval580288 : Range fixed 580288 128 := verified_hot (by decide +kernel)
private theorem interval580416 : Range fixed 580416 128 := verified_hot (by decide +kernel)
private theorem interval580544 : Range fixed 580544 128 := verified_hot (by decide +kernel)
private theorem interval580672 : Range fixed 580672 128 := verified_hot (by decide +kernel)
private theorem interval580800 : Range fixed 580800 128 := verified_hot (by decide +kernel)

theorem page564 : Range fixed 579904 1024 :=
  (((interval579904.append interval580032).append (interval580160.append interval580288)).append ((interval580416.append interval580544).append (interval580672.append interval580800)))

end Sic4.Anchor.Replay.GraphTrace
