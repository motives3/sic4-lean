import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 931137 through 932160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval931136 : Range fixed 931136 128 := verified_hot (by decide +kernel)
private theorem interval931264 : Range fixed 931264 128 := verified_hot (by decide +kernel)
private theorem interval931392 : Range fixed 931392 128 := verified_hot (by decide +kernel)
private theorem interval931520 : Range fixed 931520 128 := verified_hot (by decide +kernel)
private theorem interval931648 : Range fixed 931648 128 := verified_hot (by decide +kernel)
private theorem interval931776 : Range fixed 931776 128 := verified_hot (by decide +kernel)
private theorem interval931904 : Range fixed 931904 128 := verified_hot (by decide +kernel)
private theorem interval932032 : Range fixed 932032 128 := verified_hot (by decide +kernel)

theorem page907 : Range fixed 931136 1024 :=
  (((interval931136.append interval931264).append (interval931392.append interval931520)).append ((interval931648.append interval931776).append (interval931904.append interval932032)))

end Sic4.Anchor.Replay.GraphTrace
