import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 126273 through 127296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval126272 : Range fixed 126272 128 := verified_hot (by decide +kernel)
private theorem interval126400 : Range fixed 126400 128 := verified_hot (by decide +kernel)
private theorem interval126528 : Range fixed 126528 128 := verified_hot (by decide +kernel)
private theorem interval126656 : Range fixed 126656 128 := verified_hot (by decide +kernel)
private theorem interval126784 : Range fixed 126784 128 := verified_hot (by decide +kernel)
private theorem interval126912 : Range fixed 126912 128 := verified_hot (by decide +kernel)
private theorem interval127040 : Range fixed 127040 128 := verified_hot (by decide +kernel)
private theorem interval127168 : Range fixed 127168 128 := verified_hot (by decide +kernel)

theorem page121 : Range fixed 126272 1024 :=
  (((interval126272.append interval126400).append (interval126528.append interval126656)).append ((interval126784.append interval126912).append (interval127040.append interval127168)))

end Sic4.Anchor.Replay.GraphTrace
