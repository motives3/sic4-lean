import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 854337 through 855360. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval854336 : Range fixed 854336 128 := verified_hot (by decide +kernel)
private theorem interval854464 : Range fixed 854464 128 := verified_hot (by decide +kernel)
private theorem interval854592 : Range fixed 854592 128 := verified_hot (by decide +kernel)
private theorem interval854720 : Range fixed 854720 128 := verified_hot (by decide +kernel)
private theorem interval854848 : Range fixed 854848 128 := verified_hot (by decide +kernel)
private theorem interval854976 : Range fixed 854976 128 := verified_hot (by decide +kernel)
private theorem interval855104 : Range fixed 855104 128 := verified_hot (by decide +kernel)
private theorem interval855232 : Range fixed 855232 128 := verified_hot (by decide +kernel)

theorem page832 : Range fixed 854336 1024 :=
  (((interval854336.append interval854464).append (interval854592.append interval854720)).append ((interval854848.append interval854976).append (interval855104.append interval855232)))

end Sic4.Anchor.Replay.GraphTrace
