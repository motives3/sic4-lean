import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 553281 through 554304. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval553280 : Range fixed 553280 128 := verified_hot (by decide +kernel)
private theorem interval553408 : Range fixed 553408 128 := verified_hot (by decide +kernel)
private theorem interval553536 : Range fixed 553536 128 := verified_hot (by decide +kernel)
private theorem interval553664 : Range fixed 553664 128 := verified_hot (by decide +kernel)
private theorem interval553792 : Range fixed 553792 128 := verified_hot (by decide +kernel)
private theorem interval553920 : Range fixed 553920 128 := verified_hot (by decide +kernel)
private theorem interval554048 : Range fixed 554048 128 := verified_hot (by decide +kernel)
private theorem interval554176 : Range fixed 554176 128 := verified_hot (by decide +kernel)

theorem page538 : Range fixed 553280 1024 :=
  (((interval553280.append interval553408).append (interval553536.append interval553664)).append ((interval553792.append interval553920).append (interval554048.append interval554176)))

end Sic4.Anchor.Replay.GraphTrace
