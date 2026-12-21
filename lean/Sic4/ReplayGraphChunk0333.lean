import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 343361 through 344384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval343360 : Range fixed 343360 128 := verified_hot (by decide +kernel)
private theorem interval343488 : Range fixed 343488 128 := verified_hot (by decide +kernel)
private theorem interval343616 : Range fixed 343616 128 := verified_hot (by decide +kernel)
private theorem interval343744 : Range fixed 343744 128 := verified_hot (by decide +kernel)
private theorem interval343872 : Range fixed 343872 128 := verified_hot (by decide +kernel)
private theorem interval344000 : Range fixed 344000 128 := verified_hot (by decide +kernel)
private theorem interval344128 : Range fixed 344128 128 := verified_hot (by decide +kernel)
private theorem interval344256 : Range fixed 344256 128 := verified_hot (by decide +kernel)

theorem page333 : Range fixed 343360 1024 :=
  (((interval343360.append interval343488).append (interval343616.append interval343744)).append ((interval343872.append interval344000).append (interval344128.append interval344256)))

end Sic4.Anchor.Replay.GraphTrace
