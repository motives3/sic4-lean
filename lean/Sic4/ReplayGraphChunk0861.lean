import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 884033 through 885056. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval884032 : Range fixed 884032 128 := verified_hot (by decide +kernel)
private theorem interval884160 : Range fixed 884160 128 := verified_hot (by decide +kernel)
private theorem interval884288 : Range fixed 884288 128 := verified_hot (by decide +kernel)
private theorem interval884416 : Range fixed 884416 128 := verified_hot (by decide +kernel)
private theorem interval884544 : Range fixed 884544 128 := verified_hot (by decide +kernel)
private theorem interval884672 : Range fixed 884672 128 := verified_hot (by decide +kernel)
private theorem interval884800 : Range fixed 884800 128 := verified_hot (by decide +kernel)
private theorem interval884928 : Range fixed 884928 128 := verified_hot (by decide +kernel)

theorem page861 : Range fixed 884032 1024 :=
  (((interval884032.append interval884160).append (interval884288.append interval884416)).append ((interval884544.append interval884672).append (interval884800.append interval884928)))

end Sic4.Anchor.Replay.GraphTrace
