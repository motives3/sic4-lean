import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 297281 through 298304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval297280 : Range fixed 297280 128 := verified_hot (by decide +kernel)
private theorem interval297408 : Range fixed 297408 128 := verified_hot (by decide +kernel)
private theorem interval297536 : Range fixed 297536 128 := verified_hot (by decide +kernel)
private theorem interval297664 : Range fixed 297664 128 := verified_hot (by decide +kernel)
private theorem interval297792 : Range fixed 297792 128 := verified_hot (by decide +kernel)
private theorem interval297920 : Range fixed 297920 128 := verified_hot (by decide +kernel)
private theorem interval298048 : Range fixed 298048 128 := verified_hot (by decide +kernel)
private theorem interval298176 : Range fixed 298176 128 := verified_hot (by decide +kernel)

theorem page288 : Range fixed 297280 1024 :=
  (((interval297280.append interval297408).append (interval297536.append interval297664)).append ((interval297792.append interval297920).append (interval298048.append interval298176)))

end Sic4.Anchor.Replay.GraphTrace
