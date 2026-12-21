import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 425281 through 426304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval425280 : Range fixed 425280 128 := verified_hot (by decide +kernel)
private theorem interval425408 : Range fixed 425408 128 := verified_hot (by decide +kernel)
private theorem interval425536 : Range fixed 425536 128 := verified_hot (by decide +kernel)
private theorem interval425664 : Range fixed 425664 128 := verified_hot (by decide +kernel)
private theorem interval425792 : Range fixed 425792 128 := verified_hot (by decide +kernel)
private theorem interval425920 : Range fixed 425920 128 := verified_hot (by decide +kernel)
private theorem interval426048 : Range fixed 426048 128 := verified_hot (by decide +kernel)
private theorem interval426176 : Range fixed 426176 128 := verified_hot (by decide +kernel)

theorem page413 : Range fixed 425280 1024 :=
  (((interval425280.append interval425408).append (interval425536.append interval425664)).append ((interval425792.append interval425920).append (interval426048.append interval426176)))

end Sic4.Anchor.Replay.GraphTrace
