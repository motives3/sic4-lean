import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 990529 through 991552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval990528 : Range fixed 990528 128 := verified_hot (by decide +kernel)
private theorem interval990656 : Range fixed 990656 128 := verified_hot (by decide +kernel)
private theorem interval990784 : Range fixed 990784 128 := verified_hot (by decide +kernel)
private theorem interval990912 : Range fixed 990912 128 := verified_hot (by decide +kernel)
private theorem interval991040 : Range fixed 991040 128 := verified_hot (by decide +kernel)
private theorem interval991168 : Range fixed 991168 128 := verified_hot (by decide +kernel)
private theorem interval991296 : Range fixed 991296 128 := verified_hot (by decide +kernel)
private theorem interval991424 : Range fixed 991424 128 := verified_hot (by decide +kernel)

theorem page965 : Range fixed 990528 1024 :=
  (((interval990528.append interval990656).append (interval990784.append interval990912)).append ((interval991040.append interval991168).append (interval991296.append interval991424)))

end Sic4.Anchor.Replay.GraphTrace
