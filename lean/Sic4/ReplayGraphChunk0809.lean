import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 830785 through 831808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval830784 : Range fixed 830784 128 := verified_hot (by decide +kernel)
private theorem interval830912 : Range fixed 830912 128 := verified_hot (by decide +kernel)
private theorem interval831040 : Range fixed 831040 128 := verified_hot (by decide +kernel)
private theorem interval831168 : Range fixed 831168 128 := verified_hot (by decide +kernel)
private theorem interval831296 : Range fixed 831296 128 := verified_hot (by decide +kernel)
private theorem interval831424 : Range fixed 831424 128 := verified_hot (by decide +kernel)
private theorem interval831552 : Range fixed 831552 128 := verified_hot (by decide +kernel)
private theorem interval831680 : Range fixed 831680 128 := verified_hot (by decide +kernel)

theorem page809 : Range fixed 830784 1024 :=
  (((interval830784.append interval830912).append (interval831040.append interval831168)).append ((interval831296.append interval831424).append (interval831552.append interval831680)))

end Sic4.Anchor.Replay.GraphTrace
