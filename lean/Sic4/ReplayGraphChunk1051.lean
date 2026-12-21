import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1078593 through 1079616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1078592 : Range fixed 1078592 128 := verified_hot (by decide +kernel)
private theorem interval1078720 : Range fixed 1078720 128 := verified_hot (by decide +kernel)
private theorem interval1078848 : Range fixed 1078848 128 := verified_hot (by decide +kernel)
private theorem interval1078976 : Range fixed 1078976 128 := verified_hot (by decide +kernel)
private theorem interval1079104 : Range fixed 1079104 128 := verified_hot (by decide +kernel)
private theorem interval1079232 : Range fixed 1079232 128 := verified_hot (by decide +kernel)
private theorem interval1079360 : Range fixed 1079360 128 := verified_hot (by decide +kernel)
private theorem interval1079488 : Range fixed 1079488 128 := verified_hot (by decide +kernel)

theorem page1051 : Range fixed 1078592 1024 :=
  (((interval1078592.append interval1078720).append (interval1078848.append interval1078976)).append ((interval1079104.append interval1079232).append (interval1079360.append interval1079488)))

end Sic4.Anchor.Replay.GraphTrace
