import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 78145 through 79168. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval78144 : Range fixed 78144 128 := verified_hot (by decide +kernel)
private theorem interval78272 : Range fixed 78272 128 := verified_hot (by decide +kernel)
private theorem interval78400 : Range fixed 78400 128 := verified_hot (by decide +kernel)
private theorem interval78528 : Range fixed 78528 128 := verified_hot (by decide +kernel)
private theorem interval78656 : Range fixed 78656 128 := verified_hot (by decide +kernel)
private theorem interval78784 : Range fixed 78784 128 := verified_hot (by decide +kernel)
private theorem interval78912 : Range fixed 78912 128 := verified_hot (by decide +kernel)
private theorem interval79040 : Range fixed 79040 128 := verified_hot (by decide +kernel)

theorem page74 : Range fixed 78144 1024 :=
  (((interval78144.append interval78272).append (interval78400.append interval78528)).append ((interval78656.append interval78784).append (interval78912.append interval79040)))

end Sic4.Anchor.Replay.GraphTrace
