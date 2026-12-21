import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 437569 through 438592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval437568 : Range fixed 437568 128 := verified_hot (by decide +kernel)
private theorem interval437696 : Range fixed 437696 128 := verified_hot (by decide +kernel)
private theorem interval437824 : Range fixed 437824 128 := verified_hot (by decide +kernel)
private theorem interval437952 : Range fixed 437952 128 := verified_hot (by decide +kernel)
private theorem interval438080 : Range fixed 438080 128 := verified_hot (by decide +kernel)
private theorem interval438208 : Range fixed 438208 128 := verified_hot (by decide +kernel)
private theorem interval438336 : Range fixed 438336 128 := verified_hot (by decide +kernel)
private theorem interval438464 : Range fixed 438464 128 := verified_hot (by decide +kernel)

theorem page425 : Range fixed 437568 1024 :=
  (((interval437568.append interval437696).append (interval437824.append interval437952)).append ((interval438080.append interval438208).append (interval438336.append interval438464)))

end Sic4.Anchor.Replay.GraphTrace
