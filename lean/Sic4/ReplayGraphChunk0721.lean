import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 740673 through 741696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval740672 : Range fixed 740672 128 := verified_hot (by decide +kernel)
private theorem interval740800 : Range fixed 740800 128 := verified_hot (by decide +kernel)
private theorem interval740928 : Range fixed 740928 128 := verified_hot (by decide +kernel)
private theorem interval741056 : Range fixed 741056 128 := verified_hot (by decide +kernel)
private theorem interval741184 : Range fixed 741184 128 := verified_hot (by decide +kernel)
private theorem interval741312 : Range fixed 741312 128 := verified_hot (by decide +kernel)
private theorem interval741440 : Range fixed 741440 128 := verified_hot (by decide +kernel)
private theorem interval741568 : Range fixed 741568 128 := verified_hot (by decide +kernel)

theorem page721 : Range fixed 740672 1024 :=
  (((interval740672.append interval740800).append (interval740928.append interval741056)).append ((interval741184.append interval741312).append (interval741440.append interval741568)))

end Sic4.Anchor.Replay.GraphTrace
