import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 995649 through 996672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval995648 : Range fixed 995648 128 := verified_hot (by decide +kernel)
private theorem interval995776 : Range fixed 995776 128 := verified_hot (by decide +kernel)
private theorem interval995904 : Range fixed 995904 128 := verified_hot (by decide +kernel)
private theorem interval996032 : Range fixed 996032 128 := verified_hot (by decide +kernel)
private theorem interval996160 : Range fixed 996160 128 := verified_hot (by decide +kernel)
private theorem interval996288 : Range fixed 996288 128 := verified_hot (by decide +kernel)
private theorem interval996416 : Range fixed 996416 128 := verified_hot (by decide +kernel)
private theorem interval996544 : Range fixed 996544 128 := verified_hot (by decide +kernel)

theorem page970 : Range fixed 995648 1024 :=
  (((interval995648.append interval995776).append (interval995904.append interval996032)).append ((interval996160.append interval996288).append (interval996416.append interval996544)))

end Sic4.Anchor.Replay.GraphTrace
