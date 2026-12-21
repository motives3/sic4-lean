import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 911681 through 912704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval911680 : Range fixed 911680 128 := verified_hot (by decide +kernel)
private theorem interval911808 : Range fixed 911808 128 := verified_hot (by decide +kernel)
private theorem interval911936 : Range fixed 911936 128 := verified_hot (by decide +kernel)
private theorem interval912064 : Range fixed 912064 128 := verified_hot (by decide +kernel)
private theorem interval912192 : Range fixed 912192 128 := verified_hot (by decide +kernel)
private theorem interval912320 : Range fixed 912320 128 := verified_hot (by decide +kernel)
private theorem interval912448 : Range fixed 912448 128 := verified_hot (by decide +kernel)
private theorem interval912576 : Range fixed 912576 128 := verified_hot (by decide +kernel)

theorem page888 : Range fixed 911680 1024 :=
  (((interval911680.append interval911808).append (interval911936.append interval912064)).append ((interval912192.append interval912320).append (interval912448.append interval912576)))

end Sic4.Anchor.Replay.GraphTrace
