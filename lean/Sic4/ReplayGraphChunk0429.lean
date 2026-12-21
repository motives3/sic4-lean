import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 441665 through 442688. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval441664 : Range fixed 441664 128 := verified_hot (by decide +kernel)
private theorem interval441792 : Range fixed 441792 128 := verified_hot (by decide +kernel)
private theorem interval441920 : Range fixed 441920 128 := verified_hot (by decide +kernel)
private theorem interval442048 : Range fixed 442048 128 := verified_hot (by decide +kernel)
private theorem interval442176 : Range fixed 442176 128 := verified_hot (by decide +kernel)
private theorem interval442304 : Range fixed 442304 128 := verified_hot (by decide +kernel)
private theorem interval442432 : Range fixed 442432 128 := verified_hot (by decide +kernel)
private theorem interval442560 : Range fixed 442560 128 := verified_hot (by decide +kernel)

theorem page429 : Range fixed 441664 1024 :=
  (((interval441664.append interval441792).append (interval441920.append interval442048)).append ((interval442176.append interval442304).append (interval442432.append interval442560)))

end Sic4.Anchor.Replay.GraphTrace
