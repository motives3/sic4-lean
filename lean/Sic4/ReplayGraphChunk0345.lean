import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 355649 through 356672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval355648 : Range fixed 355648 128 := verified_hot (by decide +kernel)
private theorem interval355776 : Range fixed 355776 128 := verified_hot (by decide +kernel)
private theorem interval355904 : Range fixed 355904 128 := verified_hot (by decide +kernel)
private theorem interval356032 : Range fixed 356032 128 := verified_hot (by decide +kernel)
private theorem interval356160 : Range fixed 356160 128 := verified_hot (by decide +kernel)
private theorem interval356288 : Range fixed 356288 128 := verified_hot (by decide +kernel)
private theorem interval356416 : Range fixed 356416 128 := verified_hot (by decide +kernel)
private theorem interval356544 : Range fixed 356544 128 := verified_hot (by decide +kernel)

theorem page345 : Range fixed 355648 1024 :=
  (((interval355648.append interval355776).append (interval355904.append interval356032)).append ((interval356160.append interval356288).append (interval356416.append interval356544)))

end Sic4.Anchor.Replay.GraphTrace
