import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 348481 through 349504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval348480 : Range fixed 348480 128 := verified_hot (by decide +kernel)
private theorem interval348608 : Range fixed 348608 128 := verified_hot (by decide +kernel)
private theorem interval348736 : Range fixed 348736 128 := verified_hot (by decide +kernel)
private theorem interval348864 : Range fixed 348864 128 := verified_hot (by decide +kernel)
private theorem interval348992 : Range fixed 348992 128 := verified_hot (by decide +kernel)
private theorem interval349120 : Range fixed 349120 128 := verified_hot (by decide +kernel)
private theorem interval349248 : Range fixed 349248 128 := verified_hot (by decide +kernel)
private theorem interval349376 : Range fixed 349376 128 := verified_hot (by decide +kernel)

theorem page338 : Range fixed 348480 1024 :=
  (((interval348480.append interval348608).append (interval348736.append interval348864)).append ((interval348992.append interval349120).append (interval349248.append interval349376)))

end Sic4.Anchor.Replay.GraphTrace
