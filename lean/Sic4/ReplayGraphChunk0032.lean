import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 35137 through 36160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval35136 : Range fixed 35136 128 := verified_hot (by decide +kernel)
private theorem interval35264 : Range fixed 35264 128 := verified_hot (by decide +kernel)
private theorem interval35392 : Range fixed 35392 128 := verified_hot (by decide +kernel)
private theorem interval35520 : Range fixed 35520 128 := verified_hot (by decide +kernel)
private theorem interval35648 : Range fixed 35648 128 := verified_hot (by decide +kernel)
private theorem interval35776 : Range fixed 35776 128 := verified_hot (by decide +kernel)
private theorem interval35904 : Range fixed 35904 128 := verified_hot (by decide +kernel)
private theorem interval36032 : Range fixed 36032 128 := verified_hot (by decide +kernel)

theorem page32 : Range fixed 35136 1024 :=
  (((interval35136.append interval35264).append (interval35392.append interval35520)).append ((interval35648.append interval35776).append (interval35904.append interval36032)))

end Sic4.Anchor.Replay.GraphTrace
