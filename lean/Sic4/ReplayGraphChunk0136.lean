import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 141633 through 142656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval141632 : Range fixed 141632 128 := verified_hot (by decide +kernel)
private theorem interval141760 : Range fixed 141760 128 := verified_hot (by decide +kernel)
private theorem interval141888 : Range fixed 141888 128 := verified_hot (by decide +kernel)
private theorem interval142016 : Range fixed 142016 128 := verified_hot (by decide +kernel)
private theorem interval142144 : Range fixed 142144 128 := verified_hot (by decide +kernel)
private theorem interval142272 : Range fixed 142272 128 := verified_hot (by decide +kernel)
private theorem interval142400 : Range fixed 142400 128 := verified_hot (by decide +kernel)
private theorem interval142528 : Range fixed 142528 128 := verified_hot (by decide +kernel)

theorem page136 : Range fixed 141632 1024 :=
  (((interval141632.append interval141760).append (interval141888.append interval142016)).append ((interval142144.append interval142272).append (interval142400.append interval142528)))

end Sic4.Anchor.Replay.GraphTrace
