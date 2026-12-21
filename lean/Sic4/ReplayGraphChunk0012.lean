import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 14657 through 15680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval14656 : Range fixed 14656 128 := verified_hot (by decide +kernel)
private theorem interval14784 : Range fixed 14784 128 := verified_hot (by decide +kernel)
private theorem interval14912 : Range fixed 14912 128 := verified_hot (by decide +kernel)
private theorem interval15040 : Range fixed 15040 128 := verified_hot (by decide +kernel)
private theorem interval15168 : Range fixed 15168 128 := verified_hot (by decide +kernel)
private theorem interval15296 : Range fixed 15296 128 := verified_hot (by decide +kernel)
private theorem interval15424 : Range fixed 15424 128 := verified_hot (by decide +kernel)
private theorem interval15552 : Range fixed 15552 128 := verified_hot (by decide +kernel)

theorem page12 : Range fixed 14656 1024 :=
  (((interval14656.append interval14784).append (interval14912.append interval15040)).append ((interval15168.append interval15296).append (interval15424.append interval15552)))

end Sic4.Anchor.Replay.GraphTrace
