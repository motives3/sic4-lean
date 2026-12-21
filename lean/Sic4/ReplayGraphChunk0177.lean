import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 183617 through 184640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval183616 : Range fixed 183616 128 := verified_hot (by decide +kernel)
private theorem interval183744 : Range fixed 183744 128 := verified_hot (by decide +kernel)
private theorem interval183872 : Range fixed 183872 128 := verified_hot (by decide +kernel)
private theorem interval184000 : Range fixed 184000 128 := verified_hot (by decide +kernel)
private theorem interval184128 : Range fixed 184128 128 := verified_hot (by decide +kernel)
private theorem interval184256 : Range fixed 184256 128 := verified_hot (by decide +kernel)
private theorem interval184384 : Range fixed 184384 128 := verified_hot (by decide +kernel)
private theorem interval184512 : Range fixed 184512 128 := verified_hot (by decide +kernel)

theorem page177 : Range fixed 183616 1024 :=
  (((interval183616.append interval183744).append (interval183872.append interval184000)).append ((interval184128.append interval184256).append (interval184384.append interval184512)))

end Sic4.Anchor.Replay.GraphTrace
