import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 688449 through 689472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval688448 : Range fixed 688448 128 := verified_hot (by decide +kernel)
private theorem interval688576 : Range fixed 688576 128 := verified_hot (by decide +kernel)
private theorem interval688704 : Range fixed 688704 128 := verified_hot (by decide +kernel)
private theorem interval688832 : Range fixed 688832 128 := verified_hot (by decide +kernel)
private theorem interval688960 : Range fixed 688960 128 := verified_hot (by decide +kernel)
private theorem interval689088 : Range fixed 689088 128 := verified_hot (by decide +kernel)
private theorem interval689216 : Range fixed 689216 128 := verified_hot (by decide +kernel)
private theorem interval689344 : Range fixed 689344 128 := verified_hot (by decide +kernel)

theorem page670 : Range fixed 688448 1024 :=
  (((interval688448.append interval688576).append (interval688704.append interval688832)).append ((interval688960.append interval689088).append (interval689216.append interval689344)))

end Sic4.Anchor.Replay.GraphTrace
