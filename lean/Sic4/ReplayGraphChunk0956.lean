import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 981313 through 982336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval981312 : Range fixed 981312 128 := verified_hot (by decide +kernel)
private theorem interval981440 : Range fixed 981440 128 := verified_hot (by decide +kernel)
private theorem interval981568 : Range fixed 981568 128 := verified_hot (by decide +kernel)
private theorem interval981696 : Range fixed 981696 128 := verified_hot (by decide +kernel)
private theorem interval981824 : Range fixed 981824 128 := verified_hot (by decide +kernel)
private theorem interval981952 : Range fixed 981952 128 := verified_hot (by decide +kernel)
private theorem interval982080 : Range fixed 982080 128 := verified_hot (by decide +kernel)
private theorem interval982208 : Range fixed 982208 128 := verified_hot (by decide +kernel)

theorem page956 : Range fixed 981312 1024 :=
  (((interval981312.append interval981440).append (interval981568.append interval981696)).append ((interval981824.append interval981952).append (interval982080.append interval982208)))

end Sic4.Anchor.Replay.GraphTrace
