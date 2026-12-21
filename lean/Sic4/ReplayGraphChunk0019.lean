import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 21825 through 22848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval21824 : Range fixed 21824 128 := verified_hot (by decide +kernel)
private theorem interval21952 : Range fixed 21952 128 := verified_hot (by decide +kernel)
private theorem interval22080 : Range fixed 22080 128 := verified_hot (by decide +kernel)
private theorem interval22208 : Range fixed 22208 128 := verified_hot (by decide +kernel)
private theorem interval22336 : Range fixed 22336 128 := verified_hot (by decide +kernel)
private theorem interval22464 : Range fixed 22464 128 := verified_hot (by decide +kernel)
private theorem interval22592 : Range fixed 22592 128 := verified_hot (by decide +kernel)
private theorem interval22720 : Range fixed 22720 128 := verified_hot (by decide +kernel)

theorem page19 : Range fixed 21824 1024 :=
  (((interval21824.append interval21952).append (interval22080.append interval22208)).append ((interval22336.append interval22464).append (interval22592.append interval22720)))

end Sic4.Anchor.Replay.GraphTrace
