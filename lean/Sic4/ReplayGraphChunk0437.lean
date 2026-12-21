import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 449857 through 450880. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval449856 : Range fixed 449856 128 := verified_hot (by decide +kernel)
private theorem interval449984 : Range fixed 449984 128 := verified_hot (by decide +kernel)
private theorem interval450112 : Range fixed 450112 128 := verified_hot (by decide +kernel)
private theorem interval450240 : Range fixed 450240 128 := verified_hot (by decide +kernel)
private theorem interval450368 : Range fixed 450368 128 := verified_hot (by decide +kernel)
private theorem interval450496 : Range fixed 450496 128 := verified_hot (by decide +kernel)
private theorem interval450624 : Range fixed 450624 128 := verified_hot (by decide +kernel)
private theorem interval450752 : Range fixed 450752 128 := verified_hot (by decide +kernel)

theorem page437 : Range fixed 449856 1024 :=
  (((interval449856.append interval449984).append (interval450112.append interval450240)).append ((interval450368.append interval450496).append (interval450624.append interval450752)))

end Sic4.Anchor.Replay.GraphTrace
