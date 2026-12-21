import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 226625 through 227648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval226624 : Range fixed 226624 128 := verified_hot (by decide +kernel)
private theorem interval226752 : Range fixed 226752 128 := verified_hot (by decide +kernel)
private theorem interval226880 : Range fixed 226880 128 := verified_hot (by decide +kernel)
private theorem interval227008 : Range fixed 227008 128 := verified_hot (by decide +kernel)
private theorem interval227136 : Range fixed 227136 128 := verified_hot (by decide +kernel)
private theorem interval227264 : Range fixed 227264 128 := verified_hot (by decide +kernel)
private theorem interval227392 : Range fixed 227392 128 := verified_hot (by decide +kernel)
private theorem interval227520 : Range fixed 227520 128 := verified_hot (by decide +kernel)

theorem page219 : Range fixed 226624 1024 :=
  (((interval226624.append interval226752).append (interval226880.append interval227008)).append ((interval227136.append interval227264).append (interval227392.append interval227520)))

end Sic4.Anchor.Replay.GraphTrace
