import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 131393 through 132416. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval131392 : Range fixed 131392 128 := verified_hot (by decide +kernel)
private theorem interval131520 : Range fixed 131520 128 := verified_hot (by decide +kernel)
private theorem interval131648 : Range fixed 131648 128 := verified_hot (by decide +kernel)
private theorem interval131776 : Range fixed 131776 128 := verified_hot (by decide +kernel)
private theorem interval131904 : Range fixed 131904 128 := verified_hot (by decide +kernel)
private theorem interval132032 : Range fixed 132032 128 := verified_hot (by decide +kernel)
private theorem interval132160 : Range fixed 132160 128 := verified_hot (by decide +kernel)
private theorem interval132288 : Range fixed 132288 128 := verified_hot (by decide +kernel)

theorem page126 : Range fixed 131392 1024 :=
  (((interval131392.append interval131520).append (interval131648.append interval131776)).append ((interval131904.append interval132032).append (interval132160.append interval132288)))

end Sic4.Anchor.Replay.GraphTrace
