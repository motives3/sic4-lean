import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 527681 through 528704. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval527680 : Range fixed 527680 128 := verified_hot (by decide +kernel)
private theorem interval527808 : Range fixed 527808 128 := verified_hot (by decide +kernel)
private theorem interval527936 : Range fixed 527936 128 := verified_hot (by decide +kernel)
private theorem interval528064 : Range fixed 528064 128 := verified_hot (by decide +kernel)
private theorem interval528192 : Range fixed 528192 128 := verified_hot (by decide +kernel)
private theorem interval528320 : Range fixed 528320 128 := verified_hot (by decide +kernel)
private theorem interval528448 : Range fixed 528448 128 := verified_hot (by decide +kernel)
private theorem interval528576 : Range fixed 528576 128 := verified_hot (by decide +kernel)

theorem page513 : Range fixed 527680 1024 :=
  (((interval527680.append interval527808).append (interval527936.append interval528064)).append ((interval528192.append interval528320).append (interval528448.append interval528576)))

end Sic4.Anchor.Replay.GraphTrace
