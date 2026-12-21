import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 887105 through 888128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval887104 : Range fixed 887104 128 := verified_hot (by decide +kernel)
private theorem interval887232 : Range fixed 887232 128 := verified_hot (by decide +kernel)
private theorem interval887360 : Range fixed 887360 128 := verified_hot (by decide +kernel)
private theorem interval887488 : Range fixed 887488 128 := verified_hot (by decide +kernel)
private theorem interval887616 : Range fixed 887616 128 := verified_hot (by decide +kernel)
private theorem interval887744 : Range fixed 887744 128 := verified_hot (by decide +kernel)
private theorem interval887872 : Range fixed 887872 128 := verified_hot (by decide +kernel)
private theorem interval888000 : Range fixed 888000 128 := verified_hot (by decide +kernel)

theorem page864 : Range fixed 887104 1024 :=
  (((interval887104.append interval887232).append (interval887360.append interval887488)).append ((interval887616.append interval887744).append (interval887872.append interval888000)))

end Sic4.Anchor.Replay.GraphTrace
