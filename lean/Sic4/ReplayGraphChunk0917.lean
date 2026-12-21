import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 941377 through 942400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval941376 : Range fixed 941376 128 := verified_hot (by decide +kernel)
private theorem interval941504 : Range fixed 941504 128 := verified_hot (by decide +kernel)
private theorem interval941632 : Range fixed 941632 128 := verified_hot (by decide +kernel)
private theorem interval941760 : Range fixed 941760 128 := verified_hot (by decide +kernel)
private theorem interval941888 : Range fixed 941888 128 := verified_hot (by decide +kernel)
private theorem interval942016 : Range fixed 942016 128 := verified_hot (by decide +kernel)
private theorem interval942144 : Range fixed 942144 128 := verified_hot (by decide +kernel)
private theorem interval942272 : Range fixed 942272 128 := verified_hot (by decide +kernel)

theorem page917 : Range fixed 941376 1024 :=
  (((interval941376.append interval941504).append (interval941632.append interval941760)).append ((interval941888.append interval942016).append (interval942144.append interval942272)))

end Sic4.Anchor.Replay.GraphTrace
