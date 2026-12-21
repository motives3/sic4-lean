import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 99649 through 100672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval99648 : Range fixed 99648 128 := verified_hot (by decide +kernel)
private theorem interval99776 : Range fixed 99776 128 := verified_hot (by decide +kernel)
private theorem interval99904 : Range fixed 99904 128 := verified_hot (by decide +kernel)
private theorem interval100032 : Range fixed 100032 128 := verified_hot (by decide +kernel)
private theorem interval100160 : Range fixed 100160 128 := verified_hot (by decide +kernel)
private theorem interval100288 : Range fixed 100288 128 := verified_hot (by decide +kernel)
private theorem interval100416 : Range fixed 100416 128 := verified_hot (by decide +kernel)
private theorem interval100544 : Range fixed 100544 128 := verified_hot (by decide +kernel)

theorem page95 : Range fixed 99648 1024 :=
  (((interval99648.append interval99776).append (interval99904.append interval100032)).append ((interval100160.append interval100288).append (interval100416.append interval100544)))

end Sic4.Anchor.Replay.GraphTrace
