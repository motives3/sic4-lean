import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 855361 through 856384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval855360 : Range fixed 855360 128 := verified_hot (by decide +kernel)
private theorem interval855488 : Range fixed 855488 128 := verified_hot (by decide +kernel)
private theorem interval855616 : Range fixed 855616 128 := verified_hot (by decide +kernel)
private theorem interval855744 : Range fixed 855744 128 := verified_hot (by decide +kernel)
private theorem interval855872 : Range fixed 855872 128 := verified_hot (by decide +kernel)
private theorem interval856000 : Range fixed 856000 128 := verified_hot (by decide +kernel)
private theorem interval856128 : Range fixed 856128 128 := verified_hot (by decide +kernel)
private theorem interval856256 : Range fixed 856256 128 := verified_hot (by decide +kernel)

theorem page833 : Range fixed 855360 1024 :=
  (((interval855360.append interval855488).append (interval855616.append interval855744)).append ((interval855872.append interval856000).append (interval856128.append interval856256)))

end Sic4.Anchor.Replay.GraphTrace
