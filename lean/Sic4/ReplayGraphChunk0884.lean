import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 907585 through 908608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval907584 : Range fixed 907584 128 := verified_hot (by decide +kernel)
private theorem interval907712 : Range fixed 907712 128 := verified_hot (by decide +kernel)
private theorem interval907840 : Range fixed 907840 128 := verified_hot (by decide +kernel)
private theorem interval907968 : Range fixed 907968 128 := verified_hot (by decide +kernel)
private theorem interval908096 : Range fixed 908096 128 := verified_hot (by decide +kernel)
private theorem interval908224 : Range fixed 908224 128 := verified_hot (by decide +kernel)
private theorem interval908352 : Range fixed 908352 128 := verified_hot (by decide +kernel)
private theorem interval908480 : Range fixed 908480 128 := verified_hot (by decide +kernel)

theorem page884 : Range fixed 907584 1024 :=
  (((interval907584.append interval907712).append (interval907840.append interval907968)).append ((interval908096.append interval908224).append (interval908352.append interval908480)))

end Sic4.Anchor.Replay.GraphTrace
