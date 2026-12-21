import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 611649 through 612672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval611648 : Range fixed 611648 128 := verified_hot (by decide +kernel)
private theorem interval611776 : Range fixed 611776 128 := verified_hot (by decide +kernel)
private theorem interval611904 : Range fixed 611904 128 := verified_hot (by decide +kernel)
private theorem interval612032 : Range fixed 612032 128 := verified_hot (by decide +kernel)
private theorem interval612160 : Range fixed 612160 128 := verified_hot (by decide +kernel)
private theorem interval612288 : Range fixed 612288 128 := verified_hot (by decide +kernel)
private theorem interval612416 : Range fixed 612416 128 := verified_hot (by decide +kernel)
private theorem interval612544 : Range fixed 612544 128 := verified_hot (by decide +kernel)

theorem page595 : Range fixed 611648 1024 :=
  (((interval611648.append interval611776).append (interval611904.append interval612032)).append ((interval612160.append interval612288).append (interval612416.append interval612544)))

end Sic4.Anchor.Replay.GraphTrace
