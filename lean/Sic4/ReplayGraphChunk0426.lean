import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 438593 through 439616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval438592 : Range fixed 438592 128 := verified_hot (by decide +kernel)
private theorem interval438720 : Range fixed 438720 128 := verified_hot (by decide +kernel)
private theorem interval438848 : Range fixed 438848 128 := verified_hot (by decide +kernel)
private theorem interval438976 : Range fixed 438976 128 := verified_hot (by decide +kernel)
private theorem interval439104 : Range fixed 439104 128 := verified_hot (by decide +kernel)
private theorem interval439232 : Range fixed 439232 128 := verified_hot (by decide +kernel)
private theorem interval439360 : Range fixed 439360 128 := verified_hot (by decide +kernel)
private theorem interval439488 : Range fixed 439488 128 := verified_hot (by decide +kernel)

theorem page426 : Range fixed 438592 1024 :=
  (((interval438592.append interval438720).append (interval438848.append interval438976)).append ((interval439104.append interval439232).append (interval439360.append interval439488)))

end Sic4.Anchor.Replay.GraphTrace
