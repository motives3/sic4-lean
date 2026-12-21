import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 87361 through 88384. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval87360 : Range fixed 87360 128 := verified_hot (by decide +kernel)
private theorem interval87488 : Range fixed 87488 128 := verified_hot (by decide +kernel)
private theorem interval87616 : Range fixed 87616 128 := verified_hot (by decide +kernel)
private theorem interval87744 : Range fixed 87744 128 := verified_hot (by decide +kernel)
private theorem interval87872 : Range fixed 87872 128 := verified_hot (by decide +kernel)
private theorem interval88000 : Range fixed 88000 128 := verified_hot (by decide +kernel)
private theorem interval88128 : Range fixed 88128 128 := verified_hot (by decide +kernel)
private theorem interval88256 : Range fixed 88256 128 := verified_hot (by decide +kernel)

theorem page83 : Range fixed 87360 1024 :=
  (((interval87360.append interval87488).append (interval87616.append interval87744)).append ((interval87872.append interval88000).append (interval88128.append interval88256)))

end Sic4.Anchor.Replay.GraphTrace
