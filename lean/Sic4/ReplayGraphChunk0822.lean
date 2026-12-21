import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 844097 through 845120. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval844096 : Range fixed 844096 128 := verified_hot (by decide +kernel)
private theorem interval844224 : Range fixed 844224 128 := verified_hot (by decide +kernel)
private theorem interval844352 : Range fixed 844352 128 := verified_hot (by decide +kernel)
private theorem interval844480 : Range fixed 844480 128 := verified_hot (by decide +kernel)
private theorem interval844608 : Range fixed 844608 128 := verified_hot (by decide +kernel)
private theorem interval844736 : Range fixed 844736 128 := verified_hot (by decide +kernel)
private theorem interval844864 : Range fixed 844864 128 := verified_hot (by decide +kernel)
private theorem interval844992 : Range fixed 844992 128 := verified_hot (by decide +kernel)

theorem page822 : Range fixed 844096 1024 :=
  (((interval844096.append interval844224).append (interval844352.append interval844480)).append ((interval844608.append interval844736).append (interval844864.append interval844992)))

end Sic4.Anchor.Replay.GraphTrace
