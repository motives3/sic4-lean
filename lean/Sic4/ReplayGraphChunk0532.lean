import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 547137 through 548160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval547136 : Range fixed 547136 128 := verified_hot (by decide +kernel)
private theorem interval547264 : Range fixed 547264 128 := verified_hot (by decide +kernel)
private theorem interval547392 : Range fixed 547392 128 := verified_hot (by decide +kernel)
private theorem interval547520 : Range fixed 547520 128 := verified_hot (by decide +kernel)
private theorem interval547648 : Range fixed 547648 128 := verified_hot (by decide +kernel)
private theorem interval547776 : Range fixed 547776 128 := verified_hot (by decide +kernel)
private theorem interval547904 : Range fixed 547904 128 := verified_hot (by decide +kernel)
private theorem interval548032 : Range fixed 548032 128 := verified_hot (by decide +kernel)

theorem page532 : Range fixed 547136 1024 :=
  (((interval547136.append interval547264).append (interval547392.append interval547520)).append ((interval547648.append interval547776).append (interval547904.append interval548032)))

end Sic4.Anchor.Replay.GraphTrace
