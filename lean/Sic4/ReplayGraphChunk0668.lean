import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 686401 through 687424. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval686400 : Range fixed 686400 128 := verified_hot (by decide +kernel)
private theorem interval686528 : Range fixed 686528 128 := verified_hot (by decide +kernel)
private theorem interval686656 : Range fixed 686656 128 := verified_hot (by decide +kernel)
private theorem interval686784 : Range fixed 686784 128 := verified_hot (by decide +kernel)
private theorem interval686912 : Range fixed 686912 128 := verified_hot (by decide +kernel)
private theorem interval687040 : Range fixed 687040 128 := verified_hot (by decide +kernel)
private theorem interval687168 : Range fixed 687168 128 := verified_hot (by decide +kernel)
private theorem interval687296 : Range fixed 687296 128 := verified_hot (by decide +kernel)

theorem page668 : Range fixed 686400 1024 :=
  (((interval686400.append interval686528).append (interval686656.append interval686784)).append ((interval686912.append interval687040).append (interval687168.append interval687296)))

end Sic4.Anchor.Replay.GraphTrace
