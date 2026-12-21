import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 477505 through 478528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval477504 : Range fixed 477504 128 := verified_hot (by decide +kernel)
private theorem interval477632 : Range fixed 477632 128 := verified_hot (by decide +kernel)
private theorem interval477760 : Range fixed 477760 128 := verified_hot (by decide +kernel)
private theorem interval477888 : Range fixed 477888 128 := verified_hot (by decide +kernel)
private theorem interval478016 : Range fixed 478016 128 := verified_hot (by decide +kernel)
private theorem interval478144 : Range fixed 478144 128 := verified_hot (by decide +kernel)
private theorem interval478272 : Range fixed 478272 128 := verified_hot (by decide +kernel)
private theorem interval478400 : Range fixed 478400 128 := verified_hot (by decide +kernel)

theorem page464 : Range fixed 477504 1024 :=
  (((interval477504.append interval477632).append (interval477760.append interval477888)).append ((interval478016.append interval478144).append (interval478272.append interval478400)))

end Sic4.Anchor.Replay.GraphTrace
