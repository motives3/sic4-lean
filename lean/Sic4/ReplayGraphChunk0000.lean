import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 2369 through 3392. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval2368 : Range fixed 2368 128 := verified_hot (by decide +kernel)
private theorem interval2496 : Range fixed 2496 128 := verified_hot (by decide +kernel)
private theorem interval2624 : Range fixed 2624 128 := verified_hot (by decide +kernel)
private theorem interval2752 : Range fixed 2752 128 := verified_hot (by decide +kernel)
private theorem interval2880 : Range fixed 2880 128 := verified_hot (by decide +kernel)
private theorem interval3008 : Range fixed 3008 128 := verified_hot (by decide +kernel)
private theorem interval3136 : Range fixed 3136 128 := verified_hot (by decide +kernel)
private theorem interval3264 : Range fixed 3264 128 := verified_hot (by decide +kernel)

theorem page0 : Range fixed 2368 1024 :=
  (((interval2368.append interval2496).append (interval2624.append interval2752)).append ((interval2880.append interval3008).append (interval3136.append interval3264)))

end Sic4.Anchor.Replay.GraphTrace
