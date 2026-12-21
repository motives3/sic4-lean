import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 423233 through 424256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval423232 : Range fixed 423232 128 := verified_hot (by decide +kernel)
private theorem interval423360 : Range fixed 423360 128 := verified_hot (by decide +kernel)
private theorem interval423488 : Range fixed 423488 128 := verified_hot (by decide +kernel)
private theorem interval423616 : Range fixed 423616 128 := verified_hot (by decide +kernel)
private theorem interval423744 : Range fixed 423744 128 := verified_hot (by decide +kernel)
private theorem interval423872 : Range fixed 423872 128 := verified_hot (by decide +kernel)
private theorem interval424000 : Range fixed 424000 128 := verified_hot (by decide +kernel)
private theorem interval424128 : Range fixed 424128 128 := verified_hot (by decide +kernel)

theorem page411 : Range fixed 423232 1024 :=
  (((interval423232.append interval423360).append (interval423488.append interval423616)).append ((interval423744.append interval423872).append (interval424000.append interval424128)))

end Sic4.Anchor.Replay.GraphTrace
