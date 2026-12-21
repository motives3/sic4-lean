import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1035585 through 1036608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1035584 : Range fixed 1035584 128 := verified_hot (by decide +kernel)
private theorem interval1035712 : Range fixed 1035712 128 := verified_hot (by decide +kernel)
private theorem interval1035840 : Range fixed 1035840 128 := verified_hot (by decide +kernel)
private theorem interval1035968 : Range fixed 1035968 128 := verified_hot (by decide +kernel)
private theorem interval1036096 : Range fixed 1036096 128 := verified_hot (by decide +kernel)
private theorem interval1036224 : Range fixed 1036224 128 := verified_hot (by decide +kernel)
private theorem interval1036352 : Range fixed 1036352 128 := verified_hot (by decide +kernel)
private theorem interval1036480 : Range fixed 1036480 128 := verified_hot (by decide +kernel)

theorem page1009 : Range fixed 1035584 1024 :=
  (((interval1035584.append interval1035712).append (interval1035840.append interval1035968)).append ((interval1036096.append interval1036224).append (interval1036352.append interval1036480)))

end Sic4.Anchor.Replay.GraphTrace
