import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 309569 through 310592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval309568 : Range fixed 309568 128 := verified_hot (by decide +kernel)
private theorem interval309696 : Range fixed 309696 128 := verified_hot (by decide +kernel)
private theorem interval309824 : Range fixed 309824 128 := verified_hot (by decide +kernel)
private theorem interval309952 : Range fixed 309952 128 := verified_hot (by decide +kernel)
private theorem interval310080 : Range fixed 310080 128 := verified_hot (by decide +kernel)
private theorem interval310208 : Range fixed 310208 128 := verified_hot (by decide +kernel)
private theorem interval310336 : Range fixed 310336 128 := verified_hot (by decide +kernel)
private theorem interval310464 : Range fixed 310464 128 := verified_hot (by decide +kernel)

theorem page300 : Range fixed 309568 1024 :=
  (((interval309568.append interval309696).append (interval309824.append interval309952)).append ((interval310080.append interval310208).append (interval310336.append interval310464)))

end Sic4.Anchor.Replay.GraphTrace
