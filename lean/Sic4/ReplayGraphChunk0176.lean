import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 182593 through 183616. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval182592 : Range fixed 182592 128 := verified_hot (by decide +kernel)
private theorem interval182720 : Range fixed 182720 128 := verified_hot (by decide +kernel)
private theorem interval182848 : Range fixed 182848 128 := verified_hot (by decide +kernel)
private theorem interval182976 : Range fixed 182976 128 := verified_hot (by decide +kernel)
private theorem interval183104 : Range fixed 183104 128 := verified_hot (by decide +kernel)
private theorem interval183232 : Range fixed 183232 128 := verified_hot (by decide +kernel)
private theorem interval183360 : Range fixed 183360 128 := verified_hot (by decide +kernel)
private theorem interval183488 : Range fixed 183488 128 := verified_hot (by decide +kernel)

theorem page176 : Range fixed 182592 1024 :=
  (((interval182592.append interval182720).append (interval182848.append interval182976)).append ((interval183104.append interval183232).append (interval183360.append interval183488)))

end Sic4.Anchor.Replay.GraphTrace
