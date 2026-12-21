import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 589121 through 590144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval589120 : Range fixed 589120 128 := verified_hot (by decide +kernel)
private theorem interval589248 : Range fixed 589248 128 := verified_hot (by decide +kernel)
private theorem interval589376 : Range fixed 589376 128 := verified_hot (by decide +kernel)
private theorem interval589504 : Range fixed 589504 128 := verified_hot (by decide +kernel)
private theorem interval589632 : Range fixed 589632 128 := verified_hot (by decide +kernel)
private theorem interval589760 : Range fixed 589760 128 := verified_hot (by decide +kernel)
private theorem interval589888 : Range fixed 589888 128 := verified_hot (by decide +kernel)
private theorem interval590016 : Range fixed 590016 128 := verified_hot (by decide +kernel)

theorem page573 : Range fixed 589120 1024 :=
  (((interval589120.append interval589248).append (interval589376.append interval589504)).append ((interval589632.append interval589760).append (interval589888.append interval590016)))

end Sic4.Anchor.Replay.GraphTrace
