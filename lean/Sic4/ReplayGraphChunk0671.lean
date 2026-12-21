import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 689473 through 690496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval689472 : Range fixed 689472 128 := verified_hot (by decide +kernel)
private theorem interval689600 : Range fixed 689600 128 := verified_hot (by decide +kernel)
private theorem interval689728 : Range fixed 689728 128 := verified_hot (by decide +kernel)
private theorem interval689856 : Range fixed 689856 128 := verified_hot (by decide +kernel)
private theorem interval689984 : Range fixed 689984 128 := verified_hot (by decide +kernel)
private theorem interval690112 : Range fixed 690112 128 := verified_hot (by decide +kernel)
private theorem interval690240 : Range fixed 690240 128 := verified_hot (by decide +kernel)
private theorem interval690368 : Range fixed 690368 128 := verified_hot (by decide +kernel)

theorem page671 : Range fixed 689472 1024 :=
  (((interval689472.append interval689600).append (interval689728.append interval689856)).append ((interval689984.append interval690112).append (interval690240.append interval690368)))

end Sic4.Anchor.Replay.GraphTrace
