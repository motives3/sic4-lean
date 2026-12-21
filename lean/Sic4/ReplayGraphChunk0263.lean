import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 271681 through 272704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval271680 : Range fixed 271680 128 := verified_hot (by decide +kernel)
private theorem interval271808 : Range fixed 271808 128 := verified_hot (by decide +kernel)
private theorem interval271936 : Range fixed 271936 128 := verified_hot (by decide +kernel)
private theorem interval272064 : Range fixed 272064 128 := verified_hot (by decide +kernel)
private theorem interval272192 : Range fixed 272192 128 := verified_hot (by decide +kernel)
private theorem interval272320 : Range fixed 272320 128 := verified_hot (by decide +kernel)
private theorem interval272448 : Range fixed 272448 128 := verified_hot (by decide +kernel)
private theorem interval272576 : Range fixed 272576 128 := verified_hot (by decide +kernel)

theorem page263 : Range fixed 271680 1024 :=
  (((interval271680.append interval271808).append (interval271936.append interval272064)).append ((interval272192.append interval272320).append (interval272448.append interval272576)))

end Sic4.Anchor.Replay.GraphTrace
