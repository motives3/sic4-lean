import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 963905 through 964928. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval963904 : Range fixed 963904 128 := verified_hot (by decide +kernel)
private theorem interval964032 : Range fixed 964032 128 := verified_hot (by decide +kernel)
private theorem interval964160 : Range fixed 964160 128 := verified_hot (by decide +kernel)
private theorem interval964288 : Range fixed 964288 128 := verified_hot (by decide +kernel)
private theorem interval964416 : Range fixed 964416 128 := verified_hot (by decide +kernel)
private theorem interval964544 : Range fixed 964544 128 := verified_hot (by decide +kernel)
private theorem interval964672 : Range fixed 964672 128 := verified_hot (by decide +kernel)
private theorem interval964800 : Range fixed 964800 128 := verified_hot (by decide +kernel)

theorem page939 : Range fixed 963904 1024 :=
  (((interval963904.append interval964032).append (interval964160.append interval964288)).append ((interval964416.append interval964544).append (interval964672.append interval964800)))

end Sic4.Anchor.Replay.GraphTrace
