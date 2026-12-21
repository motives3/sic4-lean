import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 105793 through 106816. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval105792 : Range fixed 105792 128 := verified_hot (by decide +kernel)
private theorem interval105920 : Range fixed 105920 128 := verified_hot (by decide +kernel)
private theorem interval106048 : Range fixed 106048 128 := verified_hot (by decide +kernel)
private theorem interval106176 : Range fixed 106176 128 := verified_hot (by decide +kernel)
private theorem interval106304 : Range fixed 106304 128 := verified_hot (by decide +kernel)
private theorem interval106432 : Range fixed 106432 128 := verified_hot (by decide +kernel)
private theorem interval106560 : Range fixed 106560 128 := verified_hot (by decide +kernel)
private theorem interval106688 : Range fixed 106688 128 := verified_hot (by decide +kernel)

theorem page101 : Range fixed 105792 1024 :=
  (((interval105792.append interval105920).append (interval106048.append interval106176)).append ((interval106304.append interval106432).append (interval106560.append interval106688)))

end Sic4.Anchor.Replay.GraphTrace
