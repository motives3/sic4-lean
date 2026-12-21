import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1027393 through 1028416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1027392 : Range fixed 1027392 128 := verified_hot (by decide +kernel)
private theorem interval1027520 : Range fixed 1027520 128 := verified_hot (by decide +kernel)
private theorem interval1027648 : Range fixed 1027648 128 := verified_hot (by decide +kernel)
private theorem interval1027776 : Range fixed 1027776 128 := verified_hot (by decide +kernel)
private theorem interval1027904 : Range fixed 1027904 128 := verified_hot (by decide +kernel)
private theorem interval1028032 : Range fixed 1028032 128 := verified_hot (by decide +kernel)
private theorem interval1028160 : Range fixed 1028160 128 := verified_hot (by decide +kernel)
private theorem interval1028288 : Range fixed 1028288 128 := verified_hot (by decide +kernel)

theorem page1001 : Range fixed 1027392 1024 :=
  (((interval1027392.append interval1027520).append (interval1027648.append interval1027776)).append ((interval1027904.append interval1028032).append (interval1028160.append interval1028288)))

end Sic4.Anchor.Replay.GraphTrace
