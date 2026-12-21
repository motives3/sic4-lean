import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 733505 through 734528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval733504 : Range fixed 733504 128 := verified_hot (by decide +kernel)
private theorem interval733632 : Range fixed 733632 128 := verified_hot (by decide +kernel)
private theorem interval733760 : Range fixed 733760 128 := verified_hot (by decide +kernel)
private theorem interval733888 : Range fixed 733888 128 := verified_hot (by decide +kernel)
private theorem interval734016 : Range fixed 734016 128 := verified_hot (by decide +kernel)
private theorem interval734144 : Range fixed 734144 128 := verified_hot (by decide +kernel)
private theorem interval734272 : Range fixed 734272 128 := verified_hot (by decide +kernel)
private theorem interval734400 : Range fixed 734400 128 := verified_hot (by decide +kernel)

theorem page714 : Range fixed 733504 1024 :=
  (((interval733504.append interval733632).append (interval733760.append interval733888)).append ((interval734016.append interval734144).append (interval734272.append interval734400)))

end Sic4.Anchor.Replay.GraphTrace
