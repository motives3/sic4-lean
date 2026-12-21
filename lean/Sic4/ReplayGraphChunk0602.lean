import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 618817 through 619840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval618816 : Range fixed 618816 128 := verified_hot (by decide +kernel)
private theorem interval618944 : Range fixed 618944 128 := verified_hot (by decide +kernel)
private theorem interval619072 : Range fixed 619072 128 := verified_hot (by decide +kernel)
private theorem interval619200 : Range fixed 619200 128 := verified_hot (by decide +kernel)
private theorem interval619328 : Range fixed 619328 128 := verified_hot (by decide +kernel)
private theorem interval619456 : Range fixed 619456 128 := verified_hot (by decide +kernel)
private theorem interval619584 : Range fixed 619584 128 := verified_hot (by decide +kernel)
private theorem interval619712 : Range fixed 619712 128 := verified_hot (by decide +kernel)

theorem page602 : Range fixed 618816 1024 :=
  (((interval618816.append interval618944).append (interval619072.append interval619200)).append ((interval619328.append interval619456).append (interval619584.append interval619712)))

end Sic4.Anchor.Replay.GraphTrace
