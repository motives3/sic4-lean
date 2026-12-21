import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 857409 through 858432. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval857408 : Range fixed 857408 128 := verified_hot (by decide +kernel)
private theorem interval857536 : Range fixed 857536 128 := verified_hot (by decide +kernel)
private theorem interval857664 : Range fixed 857664 128 := verified_hot (by decide +kernel)
private theorem interval857792 : Range fixed 857792 128 := verified_hot (by decide +kernel)
private theorem interval857920 : Range fixed 857920 128 := verified_hot (by decide +kernel)
private theorem interval858048 : Range fixed 858048 128 := verified_hot (by decide +kernel)
private theorem interval858176 : Range fixed 858176 128 := verified_hot (by decide +kernel)
private theorem interval858304 : Range fixed 858304 128 := verified_hot (by decide +kernel)

theorem page835 : Range fixed 857408 1024 :=
  (((interval857408.append interval857536).append (interval857664.append interval857792)).append ((interval857920.append interval858048).append (interval858176.append interval858304)))

end Sic4.Anchor.Replay.GraphTrace
