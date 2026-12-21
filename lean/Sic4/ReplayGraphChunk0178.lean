import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 184641 through 185664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval184640 : Range fixed 184640 128 := verified_hot (by decide +kernel)
private theorem interval184768 : Range fixed 184768 128 := verified_hot (by decide +kernel)
private theorem interval184896 : Range fixed 184896 128 := verified_hot (by decide +kernel)
private theorem interval185024 : Range fixed 185024 128 := verified_hot (by decide +kernel)
private theorem interval185152 : Range fixed 185152 128 := verified_hot (by decide +kernel)
private theorem interval185280 : Range fixed 185280 128 := verified_hot (by decide +kernel)
private theorem interval185408 : Range fixed 185408 128 := verified_hot (by decide +kernel)
private theorem interval185536 : Range fixed 185536 128 := verified_hot (by decide +kernel)

theorem page178 : Range fixed 184640 1024 :=
  (((interval184640.append interval184768).append (interval184896.append interval185024)).append ((interval185152.append interval185280).append (interval185408.append interval185536)))

end Sic4.Anchor.Replay.GraphTrace
