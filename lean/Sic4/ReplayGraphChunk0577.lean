import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 593217 through 594240. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval593216 : Range fixed 593216 128 := verified_hot (by decide +kernel)
private theorem interval593344 : Range fixed 593344 128 := verified_hot (by decide +kernel)
private theorem interval593472 : Range fixed 593472 128 := verified_hot (by decide +kernel)
private theorem interval593600 : Range fixed 593600 128 := verified_hot (by decide +kernel)
private theorem interval593728 : Range fixed 593728 128 := verified_hot (by decide +kernel)
private theorem interval593856 : Range fixed 593856 128 := verified_hot (by decide +kernel)
private theorem interval593984 : Range fixed 593984 128 := verified_hot (by decide +kernel)
private theorem interval594112 : Range fixed 594112 128 := verified_hot (by decide +kernel)

theorem page577 : Range fixed 593216 1024 :=
  (((interval593216.append interval593344).append (interval593472.append interval593600)).append ((interval593728.append interval593856).append (interval593984.append interval594112)))

end Sic4.Anchor.Replay.GraphTrace
