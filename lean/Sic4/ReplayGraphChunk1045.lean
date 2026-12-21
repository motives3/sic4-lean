import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1072449 through 1073472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1072448 : Range fixed 1072448 128 := verified_hot (by decide +kernel)
private theorem interval1072576 : Range fixed 1072576 128 := verified_hot (by decide +kernel)
private theorem interval1072704 : Range fixed 1072704 128 := verified_hot (by decide +kernel)
private theorem interval1072832 : Range fixed 1072832 128 := verified_hot (by decide +kernel)
private theorem interval1072960 : Range fixed 1072960 128 := verified_hot (by decide +kernel)
private theorem interval1073088 : Range fixed 1073088 128 := verified_hot (by decide +kernel)
private theorem interval1073216 : Range fixed 1073216 128 := verified_hot (by decide +kernel)
private theorem interval1073344 : Range fixed 1073344 128 := verified_hot (by decide +kernel)

theorem page1045 : Range fixed 1072448 1024 :=
  (((interval1072448.append interval1072576).append (interval1072704.append interval1072832)).append ((interval1072960.append interval1073088).append (interval1073216.append interval1073344)))

end Sic4.Anchor.Replay.GraphTrace
