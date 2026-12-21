import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 269633 through 270656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval269632 : Range fixed 269632 128 := verified_hot (by decide +kernel)
private theorem interval269760 : Range fixed 269760 128 := verified_hot (by decide +kernel)
private theorem interval269888 : Range fixed 269888 128 := verified_hot (by decide +kernel)
private theorem interval270016 : Range fixed 270016 128 := verified_hot (by decide +kernel)
private theorem interval270144 : Range fixed 270144 128 := verified_hot (by decide +kernel)
private theorem interval270272 : Range fixed 270272 128 := verified_hot (by decide +kernel)
private theorem interval270400 : Range fixed 270400 128 := verified_hot (by decide +kernel)
private theorem interval270528 : Range fixed 270528 128 := verified_hot (by decide +kernel)

theorem page261 : Range fixed 269632 1024 :=
  (((interval269632.append interval269760).append (interval269888.append interval270016)).append ((interval270144.append interval270272).append (interval270400.append interval270528)))

end Sic4.Anchor.Replay.GraphTrace
