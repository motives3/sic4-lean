import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 492865 through 493888. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval492864 : Range fixed 492864 128 := verified_hot (by decide +kernel)
private theorem interval492992 : Range fixed 492992 128 := verified_hot (by decide +kernel)
private theorem interval493120 : Range fixed 493120 128 := verified_hot (by decide +kernel)
private theorem interval493248 : Range fixed 493248 128 := verified_hot (by decide +kernel)
private theorem interval493376 : Range fixed 493376 128 := verified_hot (by decide +kernel)
private theorem interval493504 : Range fixed 493504 128 := verified_hot (by decide +kernel)
private theorem interval493632 : Range fixed 493632 128 := verified_hot (by decide +kernel)
private theorem interval493760 : Range fixed 493760 128 := verified_hot (by decide +kernel)

theorem page479 : Range fixed 492864 1024 :=
  (((interval492864.append interval492992).append (interval493120.append interval493248)).append ((interval493376.append interval493504).append (interval493632.append interval493760)))

end Sic4.Anchor.Replay.GraphTrace
