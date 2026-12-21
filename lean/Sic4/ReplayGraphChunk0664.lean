import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 682305 through 683328. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval682304 : Range fixed 682304 128 := verified_hot (by decide +kernel)
private theorem interval682432 : Range fixed 682432 128 := verified_hot (by decide +kernel)
private theorem interval682560 : Range fixed 682560 128 := verified_hot (by decide +kernel)
private theorem interval682688 : Range fixed 682688 128 := verified_hot (by decide +kernel)
private theorem interval682816 : Range fixed 682816 128 := verified_hot (by decide +kernel)
private theorem interval682944 : Range fixed 682944 128 := verified_hot (by decide +kernel)
private theorem interval683072 : Range fixed 683072 128 := verified_hot (by decide +kernel)
private theorem interval683200 : Range fixed 683200 128 := verified_hot (by decide +kernel)

theorem page664 : Range fixed 682304 1024 :=
  (((interval682304.append interval682432).append (interval682560.append interval682688)).append ((interval682816.append interval682944).append (interval683072.append interval683200)))

end Sic4.Anchor.Replay.GraphTrace
