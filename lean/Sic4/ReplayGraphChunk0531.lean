import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 546113 through 547136. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval546112 : Range fixed 546112 128 := verified_hot (by decide +kernel)
private theorem interval546240 : Range fixed 546240 128 := verified_hot (by decide +kernel)
private theorem interval546368 : Range fixed 546368 128 := verified_hot (by decide +kernel)
private theorem interval546496 : Range fixed 546496 128 := verified_hot (by decide +kernel)
private theorem interval546624 : Range fixed 546624 128 := verified_hot (by decide +kernel)
private theorem interval546752 : Range fixed 546752 128 := verified_hot (by decide +kernel)
private theorem interval546880 : Range fixed 546880 128 := verified_hot (by decide +kernel)
private theorem interval547008 : Range fixed 547008 128 := verified_hot (by decide +kernel)

theorem page531 : Range fixed 546112 1024 :=
  (((interval546112.append interval546240).append (interval546368.append interval546496)).append ((interval546624.append interval546752).append (interval546880.append interval547008)))

end Sic4.Anchor.Replay.GraphTrace
