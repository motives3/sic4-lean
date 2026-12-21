import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 391489 through 392512. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval391488 : Range fixed 391488 128 := verified_hot (by decide +kernel)
private theorem interval391616 : Range fixed 391616 128 := verified_hot (by decide +kernel)
private theorem interval391744 : Range fixed 391744 128 := verified_hot (by decide +kernel)
private theorem interval391872 : Range fixed 391872 128 := verified_hot (by decide +kernel)
private theorem interval392000 : Range fixed 392000 128 := verified_hot (by decide +kernel)
private theorem interval392128 : Range fixed 392128 128 := verified_hot (by decide +kernel)
private theorem interval392256 : Range fixed 392256 128 := verified_hot (by decide +kernel)
private theorem interval392384 : Range fixed 392384 128 := verified_hot (by decide +kernel)

theorem page380 : Range fixed 391488 1024 :=
  (((interval391488.append interval391616).append (interval391744.append interval391872)).append ((interval392000.append interval392128).append (interval392256.append interval392384)))

end Sic4.Anchor.Replay.GraphTrace
