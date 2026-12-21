import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 44353 through 45376. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval44352 : Range fixed 44352 128 := verified_hot (by decide +kernel)
private theorem interval44480 : Range fixed 44480 128 := verified_hot (by decide +kernel)
private theorem interval44608 : Range fixed 44608 128 := verified_hot (by decide +kernel)
private theorem interval44736 : Range fixed 44736 128 := verified_hot (by decide +kernel)
private theorem interval44864 : Range fixed 44864 128 := verified_hot (by decide +kernel)
private theorem interval44992 : Range fixed 44992 128 := verified_hot (by decide +kernel)
private theorem interval45120 : Range fixed 45120 128 := verified_hot (by decide +kernel)
private theorem interval45248 : Range fixed 45248 128 := verified_hot (by decide +kernel)

theorem page41 : Range fixed 44352 1024 :=
  (((interval44352.append interval44480).append (interval44608.append interval44736)).append ((interval44864.append interval44992).append (interval45120.append interval45248)))

end Sic4.Anchor.Replay.GraphTrace
