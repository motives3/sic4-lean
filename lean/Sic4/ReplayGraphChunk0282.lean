import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 291137 through 292160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval291136 : Range fixed 291136 128 := verified_hot (by decide +kernel)
private theorem interval291264 : Range fixed 291264 128 := verified_hot (by decide +kernel)
private theorem interval291392 : Range fixed 291392 128 := verified_hot (by decide +kernel)
private theorem interval291520 : Range fixed 291520 128 := verified_hot (by decide +kernel)
private theorem interval291648 : Range fixed 291648 128 := verified_hot (by decide +kernel)
private theorem interval291776 : Range fixed 291776 128 := verified_hot (by decide +kernel)
private theorem interval291904 : Range fixed 291904 128 := verified_hot (by decide +kernel)
private theorem interval292032 : Range fixed 292032 128 := verified_hot (by decide +kernel)

theorem page282 : Range fixed 291136 1024 :=
  (((interval291136.append interval291264).append (interval291392.append interval291520)).append ((interval291648.append interval291776).append (interval291904.append interval292032)))

end Sic4.Anchor.Replay.GraphTrace
