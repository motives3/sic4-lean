import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 387393 through 388416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval387392 : Range fixed 387392 128 := verified_hot (by decide +kernel)
private theorem interval387520 : Range fixed 387520 128 := verified_hot (by decide +kernel)
private theorem interval387648 : Range fixed 387648 128 := verified_hot (by decide +kernel)
private theorem interval387776 : Range fixed 387776 128 := verified_hot (by decide +kernel)
private theorem interval387904 : Range fixed 387904 128 := verified_hot (by decide +kernel)
private theorem interval388032 : Range fixed 388032 128 := verified_hot (by decide +kernel)
private theorem interval388160 : Range fixed 388160 128 := verified_hot (by decide +kernel)
private theorem interval388288 : Range fixed 388288 128 := verified_hot (by decide +kernel)

theorem page376 : Range fixed 387392 1024 :=
  (((interval387392.append interval387520).append (interval387648.append interval387776)).append ((interval387904.append interval388032).append (interval388160.append interval388288)))

end Sic4.Anchor.Replay.GraphTrace
