import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 678209 through 679232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval678208 : Range fixed 678208 128 := verified_hot (by decide +kernel)
private theorem interval678336 : Range fixed 678336 128 := verified_hot (by decide +kernel)
private theorem interval678464 : Range fixed 678464 128 := verified_hot (by decide +kernel)
private theorem interval678592 : Range fixed 678592 128 := verified_hot (by decide +kernel)
private theorem interval678720 : Range fixed 678720 128 := verified_hot (by decide +kernel)
private theorem interval678848 : Range fixed 678848 128 := verified_hot (by decide +kernel)
private theorem interval678976 : Range fixed 678976 128 := verified_hot (by decide +kernel)
private theorem interval679104 : Range fixed 679104 128 := verified_hot (by decide +kernel)

theorem page660 : Range fixed 678208 1024 :=
  (((interval678208.append interval678336).append (interval678464.append interval678592)).append ((interval678720.append interval678848).append (interval678976.append interval679104)))

end Sic4.Anchor.Replay.GraphTrace
