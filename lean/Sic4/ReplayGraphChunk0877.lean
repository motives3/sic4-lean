import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 900417 through 901440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval900416 : Range fixed 900416 128 := verified_hot (by decide +kernel)
private theorem interval900544 : Range fixed 900544 128 := verified_hot (by decide +kernel)
private theorem interval900672 : Range fixed 900672 128 := verified_hot (by decide +kernel)
private theorem interval900800 : Range fixed 900800 128 := verified_hot (by decide +kernel)
private theorem interval900928 : Range fixed 900928 128 := verified_hot (by decide +kernel)
private theorem interval901056 : Range fixed 901056 128 := verified_hot (by decide +kernel)
private theorem interval901184 : Range fixed 901184 128 := verified_hot (by decide +kernel)
private theorem interval901312 : Range fixed 901312 128 := verified_hot (by decide +kernel)

theorem page877 : Range fixed 900416 1024 :=
  (((interval900416.append interval900544).append (interval900672.append interval900800)).append ((interval900928.append interval901056).append (interval901184.append interval901312)))

end Sic4.Anchor.Replay.GraphTrace
