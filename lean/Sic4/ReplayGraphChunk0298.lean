import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 307521 through 308544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval307520 : Range fixed 307520 128 := verified_hot (by decide +kernel)
private theorem interval307648 : Range fixed 307648 128 := verified_hot (by decide +kernel)
private theorem interval307776 : Range fixed 307776 128 := verified_hot (by decide +kernel)
private theorem interval307904 : Range fixed 307904 128 := verified_hot (by decide +kernel)
private theorem interval308032 : Range fixed 308032 128 := verified_hot (by decide +kernel)
private theorem interval308160 : Range fixed 308160 128 := verified_hot (by decide +kernel)
private theorem interval308288 : Range fixed 308288 128 := verified_hot (by decide +kernel)
private theorem interval308416 : Range fixed 308416 128 := verified_hot (by decide +kernel)

theorem page298 : Range fixed 307520 1024 :=
  (((interval307520.append interval307648).append (interval307776.append interval307904)).append ((interval308032.append interval308160).append (interval308288.append interval308416)))

end Sic4.Anchor.Replay.GraphTrace
