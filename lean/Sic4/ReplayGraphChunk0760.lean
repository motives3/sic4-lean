import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 780609 through 781632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval780608 : Range fixed 780608 128 := verified_hot (by decide +kernel)
private theorem interval780736 : Range fixed 780736 128 := verified_hot (by decide +kernel)
private theorem interval780864 : Range fixed 780864 128 := verified_hot (by decide +kernel)
private theorem interval780992 : Range fixed 780992 128 := verified_hot (by decide +kernel)
private theorem interval781120 : Range fixed 781120 128 := verified_hot (by decide +kernel)
private theorem interval781248 : Range fixed 781248 128 := verified_hot (by decide +kernel)
private theorem interval781376 : Range fixed 781376 128 := verified_hot (by decide +kernel)
private theorem interval781504 : Range fixed 781504 128 := verified_hot (by decide +kernel)

theorem page760 : Range fixed 780608 1024 :=
  (((interval780608.append interval780736).append (interval780864.append interval780992)).append ((interval781120.append interval781248).append (interval781376.append interval781504)))

end Sic4.Anchor.Replay.GraphTrace
