import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 594241 through 595264. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval594240 : Range fixed 594240 128 := verified_hot (by decide +kernel)
private theorem interval594368 : Range fixed 594368 128 := verified_hot (by decide +kernel)
private theorem interval594496 : Range fixed 594496 128 := verified_hot (by decide +kernel)
private theorem interval594624 : Range fixed 594624 128 := verified_hot (by decide +kernel)
private theorem interval594752 : Range fixed 594752 128 := verified_hot (by decide +kernel)
private theorem interval594880 : Range fixed 594880 128 := verified_hot (by decide +kernel)
private theorem interval595008 : Range fixed 595008 128 := verified_hot (by decide +kernel)
private theorem interval595136 : Range fixed 595136 128 := verified_hot (by decide +kernel)

theorem page578 : Range fixed 594240 1024 :=
  (((interval594240.append interval594368).append (interval594496.append interval594624)).append ((interval594752.append interval594880).append (interval595008.append interval595136)))

end Sic4.Anchor.Replay.GraphTrace
