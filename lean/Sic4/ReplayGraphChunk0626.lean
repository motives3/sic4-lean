import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 643393 through 644416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval643392 : Range fixed 643392 128 := verified_hot (by decide +kernel)
private theorem interval643520 : Range fixed 643520 128 := verified_hot (by decide +kernel)
private theorem interval643648 : Range fixed 643648 128 := verified_hot (by decide +kernel)
private theorem interval643776 : Range fixed 643776 128 := verified_hot (by decide +kernel)
private theorem interval643904 : Range fixed 643904 128 := verified_hot (by decide +kernel)
private theorem interval644032 : Range fixed 644032 128 := verified_hot (by decide +kernel)
private theorem interval644160 : Range fixed 644160 128 := verified_hot (by decide +kernel)
private theorem interval644288 : Range fixed 644288 128 := verified_hot (by decide +kernel)

theorem page626 : Range fixed 643392 1024 :=
  (((interval643392.append interval643520).append (interval643648.append interval643776)).append ((interval643904.append interval644032).append (interval644160.append interval644288)))

end Sic4.Anchor.Replay.GraphTrace
