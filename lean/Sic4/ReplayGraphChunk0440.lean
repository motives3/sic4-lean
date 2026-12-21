import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 452929 through 453952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval452928 : Range fixed 452928 128 := verified_hot (by decide +kernel)
private theorem interval453056 : Range fixed 453056 128 := verified_hot (by decide +kernel)
private theorem interval453184 : Range fixed 453184 128 := verified_hot (by decide +kernel)
private theorem interval453312 : Range fixed 453312 128 := verified_hot (by decide +kernel)
private theorem interval453440 : Range fixed 453440 128 := verified_hot (by decide +kernel)
private theorem interval453568 : Range fixed 453568 128 := verified_hot (by decide +kernel)
private theorem interval453696 : Range fixed 453696 128 := verified_hot (by decide +kernel)
private theorem interval453824 : Range fixed 453824 128 := verified_hot (by decide +kernel)

theorem page440 : Range fixed 452928 1024 :=
  (((interval452928.append interval453056).append (interval453184.append interval453312)).append ((interval453440.append interval453568).append (interval453696.append interval453824)))

end Sic4.Anchor.Replay.GraphTrace
