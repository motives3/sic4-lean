import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 398657 through 399680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval398656 : Range fixed 398656 128 := verified_hot (by decide +kernel)
private theorem interval398784 : Range fixed 398784 128 := verified_hot (by decide +kernel)
private theorem interval398912 : Range fixed 398912 128 := verified_hot (by decide +kernel)
private theorem interval399040 : Range fixed 399040 128 := verified_hot (by decide +kernel)
private theorem interval399168 : Range fixed 399168 128 := verified_hot (by decide +kernel)
private theorem interval399296 : Range fixed 399296 128 := verified_hot (by decide +kernel)
private theorem interval399424 : Range fixed 399424 128 := verified_hot (by decide +kernel)
private theorem interval399552 : Range fixed 399552 128 := verified_hot (by decide +kernel)

theorem page387 : Range fixed 398656 1024 :=
  (((interval398656.append interval398784).append (interval398912.append interval399040)).append ((interval399168.append interval399296).append (interval399424.append interval399552)))

end Sic4.Anchor.Replay.GraphTrace
