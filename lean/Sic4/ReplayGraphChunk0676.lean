import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 694593 through 695616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval694592 : Range fixed 694592 128 := verified_hot (by decide +kernel)
private theorem interval694720 : Range fixed 694720 128 := verified_hot (by decide +kernel)
private theorem interval694848 : Range fixed 694848 128 := verified_hot (by decide +kernel)
private theorem interval694976 : Range fixed 694976 128 := verified_hot (by decide +kernel)
private theorem interval695104 : Range fixed 695104 128 := verified_hot (by decide +kernel)
private theorem interval695232 : Range fixed 695232 128 := verified_hot (by decide +kernel)
private theorem interval695360 : Range fixed 695360 128 := verified_hot (by decide +kernel)
private theorem interval695488 : Range fixed 695488 128 := verified_hot (by decide +kernel)

theorem page676 : Range fixed 694592 1024 :=
  (((interval694592.append interval694720).append (interval694848.append interval694976)).append ((interval695104.append interval695232).append (interval695360.append interval695488)))

end Sic4.Anchor.Replay.GraphTrace
