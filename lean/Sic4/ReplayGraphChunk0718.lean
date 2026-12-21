import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 737601 through 738624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval737600 : Range fixed 737600 128 := verified_hot (by decide +kernel)
private theorem interval737728 : Range fixed 737728 128 := verified_hot (by decide +kernel)
private theorem interval737856 : Range fixed 737856 128 := verified_hot (by decide +kernel)
private theorem interval737984 : Range fixed 737984 128 := verified_hot (by decide +kernel)
private theorem interval738112 : Range fixed 738112 128 := verified_hot (by decide +kernel)
private theorem interval738240 : Range fixed 738240 128 := verified_hot (by decide +kernel)
private theorem interval738368 : Range fixed 738368 128 := verified_hot (by decide +kernel)
private theorem interval738496 : Range fixed 738496 128 := verified_hot (by decide +kernel)

theorem page718 : Range fixed 737600 1024 :=
  (((interval737600.append interval737728).append (interval737856.append interval737984)).append ((interval738112.append interval738240).append (interval738368.append interval738496)))

end Sic4.Anchor.Replay.GraphTrace
