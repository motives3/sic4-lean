import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 681281 through 682304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval681280 : Range fixed 681280 128 := verified_hot (by decide +kernel)
private theorem interval681408 : Range fixed 681408 128 := verified_hot (by decide +kernel)
private theorem interval681536 : Range fixed 681536 128 := verified_hot (by decide +kernel)
private theorem interval681664 : Range fixed 681664 128 := verified_hot (by decide +kernel)
private theorem interval681792 : Range fixed 681792 128 := verified_hot (by decide +kernel)
private theorem interval681920 : Range fixed 681920 128 := verified_hot (by decide +kernel)
private theorem interval682048 : Range fixed 682048 128 := verified_hot (by decide +kernel)
private theorem interval682176 : Range fixed 682176 128 := verified_hot (by decide +kernel)

theorem page663 : Range fixed 681280 1024 :=
  (((interval681280.append interval681408).append (interval681536.append interval681664)).append ((interval681792.append interval681920).append (interval682048.append interval682176)))

end Sic4.Anchor.Replay.GraphTrace
