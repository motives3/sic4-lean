import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 220481 through 221504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval220480 : Range fixed 220480 128 := verified_hot (by decide +kernel)
private theorem interval220608 : Range fixed 220608 128 := verified_hot (by decide +kernel)
private theorem interval220736 : Range fixed 220736 128 := verified_hot (by decide +kernel)
private theorem interval220864 : Range fixed 220864 128 := verified_hot (by decide +kernel)
private theorem interval220992 : Range fixed 220992 128 := verified_hot (by decide +kernel)
private theorem interval221120 : Range fixed 221120 128 := verified_hot (by decide +kernel)
private theorem interval221248 : Range fixed 221248 128 := verified_hot (by decide +kernel)
private theorem interval221376 : Range fixed 221376 128 := verified_hot (by decide +kernel)

theorem page213 : Range fixed 220480 1024 :=
  (((interval220480.append interval220608).append (interval220736.append interval220864)).append ((interval220992.append interval221120).append (interval221248.append interval221376)))

end Sic4.Anchor.Replay.GraphTrace
