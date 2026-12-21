import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 62785 through 63808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval62784 : Range fixed 62784 128 := verified_hot (by decide +kernel)
private theorem interval62912 : Range fixed 62912 128 := verified_hot (by decide +kernel)
private theorem interval63040 : Range fixed 63040 128 := verified_hot (by decide +kernel)
private theorem interval63168 : Range fixed 63168 128 := verified_hot (by decide +kernel)
private theorem interval63296 : Range fixed 63296 128 := verified_hot (by decide +kernel)
private theorem interval63424 : Range fixed 63424 128 := verified_hot (by decide +kernel)
private theorem interval63552 : Range fixed 63552 128 := verified_hot (by decide +kernel)
private theorem interval63680 : Range fixed 63680 128 := verified_hot (by decide +kernel)

theorem page59 : Range fixed 62784 1024 :=
  (((interval62784.append interval62912).append (interval63040.append interval63168)).append ((interval63296.append interval63424).append (interval63552.append interval63680)))

end Sic4.Anchor.Replay.GraphTrace
