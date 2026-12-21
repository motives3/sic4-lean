import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1066305 through 1067328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1066304 : Range fixed 1066304 128 := verified_hot (by decide +kernel)
private theorem interval1066432 : Range fixed 1066432 128 := verified_hot (by decide +kernel)
private theorem interval1066560 : Range fixed 1066560 128 := verified_hot (by decide +kernel)
private theorem interval1066688 : Range fixed 1066688 128 := verified_hot (by decide +kernel)
private theorem interval1066816 : Range fixed 1066816 128 := verified_hot (by decide +kernel)
private theorem interval1066944 : Range fixed 1066944 128 := verified_hot (by decide +kernel)
private theorem interval1067072 : Range fixed 1067072 128 := verified_hot (by decide +kernel)
private theorem interval1067200 : Range fixed 1067200 128 := verified_hot (by decide +kernel)

theorem page1039 : Range fixed 1066304 1024 :=
  (((interval1066304.append interval1066432).append (interval1066560.append interval1066688)).append ((interval1066816.append interval1066944).append (interval1067072.append interval1067200)))

end Sic4.Anchor.Replay.GraphTrace
