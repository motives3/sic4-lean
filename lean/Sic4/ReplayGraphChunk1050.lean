import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1077569 through 1078592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1077568 : Range fixed 1077568 128 := verified_hot (by decide +kernel)
private theorem interval1077696 : Range fixed 1077696 128 := verified_hot (by decide +kernel)
private theorem interval1077824 : Range fixed 1077824 128 := verified_hot (by decide +kernel)
private theorem interval1077952 : Range fixed 1077952 128 := verified_hot (by decide +kernel)
private theorem interval1078080 : Range fixed 1078080 128 := verified_hot (by decide +kernel)
private theorem interval1078208 : Range fixed 1078208 128 := verified_hot (by decide +kernel)
private theorem interval1078336 : Range fixed 1078336 128 := verified_hot (by decide +kernel)
private theorem interval1078464 : Range fixed 1078464 128 := verified_hot (by decide +kernel)

theorem page1050 : Range fixed 1077568 1024 :=
  (((interval1077568.append interval1077696).append (interval1077824.append interval1077952)).append ((interval1078080.append interval1078208).append (interval1078336.append interval1078464)))

end Sic4.Anchor.Replay.GraphTrace
