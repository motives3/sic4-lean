import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1075521 through 1076544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1075520 : Range fixed 1075520 128 := verified_hot (by decide +kernel)
private theorem interval1075648 : Range fixed 1075648 128 := verified_hot (by decide +kernel)
private theorem interval1075776 : Range fixed 1075776 128 := verified_hot (by decide +kernel)
private theorem interval1075904 : Range fixed 1075904 128 := verified_hot (by decide +kernel)
private theorem interval1076032 : Range fixed 1076032 128 := verified_hot (by decide +kernel)
private theorem interval1076160 : Range fixed 1076160 128 := verified_hot (by decide +kernel)
private theorem interval1076288 : Range fixed 1076288 128 := verified_hot (by decide +kernel)
private theorem interval1076416 : Range fixed 1076416 128 := verified_hot (by decide +kernel)

theorem page1048 : Range fixed 1075520 1024 :=
  (((interval1075520.append interval1075648).append (interval1075776.append interval1075904)).append ((interval1076032.append interval1076160).append (interval1076288.append interval1076416)))

end Sic4.Anchor.Replay.GraphTrace
