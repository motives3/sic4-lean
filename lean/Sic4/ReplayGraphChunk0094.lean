import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 98625 through 99648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval98624 : Range fixed 98624 128 := verified_hot (by decide +kernel)
private theorem interval98752 : Range fixed 98752 128 := verified_hot (by decide +kernel)
private theorem interval98880 : Range fixed 98880 128 := verified_hot (by decide +kernel)
private theorem interval99008 : Range fixed 99008 128 := verified_hot (by decide +kernel)
private theorem interval99136 : Range fixed 99136 128 := verified_hot (by decide +kernel)
private theorem interval99264 : Range fixed 99264 128 := verified_hot (by decide +kernel)
private theorem interval99392 : Range fixed 99392 128 := verified_hot (by decide +kernel)
private theorem interval99520 : Range fixed 99520 128 := verified_hot (by decide +kernel)

theorem page94 : Range fixed 98624 1024 :=
  (((interval98624.append interval98752).append (interval98880.append interval99008)).append ((interval99136.append interval99264).append (interval99392.append interval99520)))

end Sic4.Anchor.Replay.GraphTrace
