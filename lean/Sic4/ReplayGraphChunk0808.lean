import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 829761 through 830784. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval829760 : Range fixed 829760 128 := verified_hot (by decide +kernel)
private theorem interval829888 : Range fixed 829888 128 := verified_hot (by decide +kernel)
private theorem interval830016 : Range fixed 830016 128 := verified_hot (by decide +kernel)
private theorem interval830144 : Range fixed 830144 128 := verified_hot (by decide +kernel)
private theorem interval830272 : Range fixed 830272 128 := verified_hot (by decide +kernel)
private theorem interval830400 : Range fixed 830400 128 := verified_hot (by decide +kernel)
private theorem interval830528 : Range fixed 830528 128 := verified_hot (by decide +kernel)
private theorem interval830656 : Range fixed 830656 128 := verified_hot (by decide +kernel)

theorem page808 : Range fixed 829760 1024 :=
  (((interval829760.append interval829888).append (interval830016.append interval830144)).append ((interval830272.append interval830400).append (interval830528.append interval830656)))

end Sic4.Anchor.Replay.GraphTrace
