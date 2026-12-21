import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 254273 through 255296. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval254272 : Range fixed 254272 128 := verified_hot (by decide +kernel)
private theorem interval254400 : Range fixed 254400 128 := verified_hot (by decide +kernel)
private theorem interval254528 : Range fixed 254528 128 := verified_hot (by decide +kernel)
private theorem interval254656 : Range fixed 254656 128 := verified_hot (by decide +kernel)
private theorem interval254784 : Range fixed 254784 128 := verified_hot (by decide +kernel)
private theorem interval254912 : Range fixed 254912 128 := verified_hot (by decide +kernel)
private theorem interval255040 : Range fixed 255040 128 := verified_hot (by decide +kernel)
private theorem interval255168 : Range fixed 255168 128 := verified_hot (by decide +kernel)

theorem page246 : Range fixed 254272 1024 :=
  (((interval254272.append interval254400).append (interval254528.append interval254656)).append ((interval254784.append interval254912).append (interval255040.append interval255168)))

end Sic4.Anchor.Replay.GraphTrace
