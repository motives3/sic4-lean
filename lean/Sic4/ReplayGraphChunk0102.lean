import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 106817 through 107840. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval106816 : Range fixed 106816 128 := verified_hot (by decide +kernel)
private theorem interval106944 : Range fixed 106944 128 := verified_hot (by decide +kernel)
private theorem interval107072 : Range fixed 107072 128 := verified_hot (by decide +kernel)
private theorem interval107200 : Range fixed 107200 128 := verified_hot (by decide +kernel)
private theorem interval107328 : Range fixed 107328 128 := verified_hot (by decide +kernel)
private theorem interval107456 : Range fixed 107456 128 := verified_hot (by decide +kernel)
private theorem interval107584 : Range fixed 107584 128 := verified_hot (by decide +kernel)
private theorem interval107712 : Range fixed 107712 128 := verified_hot (by decide +kernel)

theorem page102 : Range fixed 106816 1024 :=
  (((interval106816.append interval106944).append (interval107072.append interval107200)).append ((interval107328.append interval107456).append (interval107584.append interval107712)))

end Sic4.Anchor.Replay.GraphTrace
