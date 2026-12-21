import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 582977 through 584000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval582976 : Range fixed 582976 128 := verified_hot (by decide +kernel)
private theorem interval583104 : Range fixed 583104 128 := verified_hot (by decide +kernel)
private theorem interval583232 : Range fixed 583232 128 := verified_hot (by decide +kernel)
private theorem interval583360 : Range fixed 583360 128 := verified_hot (by decide +kernel)
private theorem interval583488 : Range fixed 583488 128 := verified_hot (by decide +kernel)
private theorem interval583616 : Range fixed 583616 128 := verified_hot (by decide +kernel)
private theorem interval583744 : Range fixed 583744 128 := verified_hot (by decide +kernel)
private theorem interval583872 : Range fixed 583872 128 := verified_hot (by decide +kernel)

theorem page567 : Range fixed 582976 1024 :=
  (((interval582976.append interval583104).append (interval583232.append interval583360)).append ((interval583488.append interval583616).append (interval583744.append interval583872)))

end Sic4.Anchor.Replay.GraphTrace
