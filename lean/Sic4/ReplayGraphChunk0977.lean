import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1002817 through 1003840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1002816 : Range fixed 1002816 128 := verified_hot (by decide +kernel)
private theorem interval1002944 : Range fixed 1002944 128 := verified_hot (by decide +kernel)
private theorem interval1003072 : Range fixed 1003072 128 := verified_hot (by decide +kernel)
private theorem interval1003200 : Range fixed 1003200 128 := verified_hot (by decide +kernel)
private theorem interval1003328 : Range fixed 1003328 128 := verified_hot (by decide +kernel)
private theorem interval1003456 : Range fixed 1003456 128 := verified_hot (by decide +kernel)
private theorem interval1003584 : Range fixed 1003584 128 := verified_hot (by decide +kernel)
private theorem interval1003712 : Range fixed 1003712 128 := verified_hot (by decide +kernel)

theorem page977 : Range fixed 1002816 1024 :=
  (((interval1002816.append interval1002944).append (interval1003072.append interval1003200)).append ((interval1003328.append interval1003456).append (interval1003584.append interval1003712)))

end Sic4.Anchor.Replay.GraphTrace
