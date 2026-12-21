import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 85313 through 86336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval85312 : Range fixed 85312 128 := verified_hot (by decide +kernel)
private theorem interval85440 : Range fixed 85440 128 := verified_hot (by decide +kernel)
private theorem interval85568 : Range fixed 85568 128 := verified_hot (by decide +kernel)
private theorem interval85696 : Range fixed 85696 128 := verified_hot (by decide +kernel)
private theorem interval85824 : Range fixed 85824 128 := verified_hot (by decide +kernel)
private theorem interval85952 : Range fixed 85952 128 := verified_hot (by decide +kernel)
private theorem interval86080 : Range fixed 86080 128 := verified_hot (by decide +kernel)
private theorem interval86208 : Range fixed 86208 128 := verified_hot (by decide +kernel)

theorem page81 : Range fixed 85312 1024 :=
  (((interval85312.append interval85440).append (interval85568.append interval85696)).append ((interval85824.append interval85952).append (interval86080.append interval86208)))

end Sic4.Anchor.Replay.GraphTrace
