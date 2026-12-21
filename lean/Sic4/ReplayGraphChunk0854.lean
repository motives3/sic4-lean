import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 876865 through 877888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval876864 : Range fixed 876864 128 := verified_hot (by decide +kernel)
private theorem interval876992 : Range fixed 876992 128 := verified_hot (by decide +kernel)
private theorem interval877120 : Range fixed 877120 128 := verified_hot (by decide +kernel)
private theorem interval877248 : Range fixed 877248 128 := verified_hot (by decide +kernel)
private theorem interval877376 : Range fixed 877376 128 := verified_hot (by decide +kernel)
private theorem interval877504 : Range fixed 877504 128 := verified_hot (by decide +kernel)
private theorem interval877632 : Range fixed 877632 128 := verified_hot (by decide +kernel)
private theorem interval877760 : Range fixed 877760 128 := verified_hot (by decide +kernel)

theorem page854 : Range fixed 876864 1024 :=
  (((interval876864.append interval876992).append (interval877120.append interval877248)).append ((interval877376.append interval877504).append (interval877632.append interval877760)))

end Sic4.Anchor.Replay.GraphTrace
