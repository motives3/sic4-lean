import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1076545 through 1077568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1076544 : Range fixed 1076544 128 := verified_hot (by decide +kernel)
private theorem interval1076672 : Range fixed 1076672 128 := verified_hot (by decide +kernel)
private theorem interval1076800 : Range fixed 1076800 128 := verified_hot (by decide +kernel)
private theorem interval1076928 : Range fixed 1076928 128 := verified_hot (by decide +kernel)
private theorem interval1077056 : Range fixed 1077056 128 := verified_hot (by decide +kernel)
private theorem interval1077184 : Range fixed 1077184 128 := verified_hot (by decide +kernel)
private theorem interval1077312 : Range fixed 1077312 128 := verified_hot (by decide +kernel)
private theorem interval1077440 : Range fixed 1077440 128 := verified_hot (by decide +kernel)

theorem page1049 : Range fixed 1076544 1024 :=
  (((interval1076544.append interval1076672).append (interval1076800.append interval1076928)).append ((interval1077056.append interval1077184).append (interval1077312.append interval1077440)))

end Sic4.Anchor.Replay.GraphTrace
