import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1036609 through 1037632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1036608 : Range fixed 1036608 128 := verified_hot (by decide +kernel)
private theorem interval1036736 : Range fixed 1036736 128 := verified_hot (by decide +kernel)
private theorem interval1036864 : Range fixed 1036864 128 := verified_hot (by decide +kernel)
private theorem interval1036992 : Range fixed 1036992 128 := verified_hot (by decide +kernel)
private theorem interval1037120 : Range fixed 1037120 128 := verified_hot (by decide +kernel)
private theorem interval1037248 : Range fixed 1037248 128 := verified_hot (by decide +kernel)
private theorem interval1037376 : Range fixed 1037376 128 := verified_hot (by decide +kernel)
private theorem interval1037504 : Range fixed 1037504 128 := verified_hot (by decide +kernel)

theorem page1010 : Range fixed 1036608 1024 :=
  (((interval1036608.append interval1036736).append (interval1036864.append interval1036992)).append ((interval1037120.append interval1037248).append (interval1037376.append interval1037504)))

end Sic4.Anchor.Replay.GraphTrace
