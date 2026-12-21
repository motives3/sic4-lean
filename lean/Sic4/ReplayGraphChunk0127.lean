import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 132417 through 133440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval132416 : Range fixed 132416 128 := verified_hot (by decide +kernel)
private theorem interval132544 : Range fixed 132544 128 := verified_hot (by decide +kernel)
private theorem interval132672 : Range fixed 132672 128 := verified_hot (by decide +kernel)
private theorem interval132800 : Range fixed 132800 128 := verified_hot (by decide +kernel)
private theorem interval132928 : Range fixed 132928 128 := verified_hot (by decide +kernel)
private theorem interval133056 : Range fixed 133056 128 := verified_hot (by decide +kernel)
private theorem interval133184 : Range fixed 133184 128 := verified_hot (by decide +kernel)
private theorem interval133312 : Range fixed 133312 128 := verified_hot (by decide +kernel)

theorem page127 : Range fixed 132416 1024 :=
  (((interval132416.append interval132544).append (interval132672.append interval132800)).append ((interval132928.append interval133056).append (interval133184.append interval133312)))

end Sic4.Anchor.Replay.GraphTrace
