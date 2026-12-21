import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 597313 through 598336. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval597312 : Range fixed 597312 128 := verified_hot (by decide +kernel)
private theorem interval597440 : Range fixed 597440 128 := verified_hot (by decide +kernel)
private theorem interval597568 : Range fixed 597568 128 := verified_hot (by decide +kernel)
private theorem interval597696 : Range fixed 597696 128 := verified_hot (by decide +kernel)
private theorem interval597824 : Range fixed 597824 128 := verified_hot (by decide +kernel)
private theorem interval597952 : Range fixed 597952 128 := verified_hot (by decide +kernel)
private theorem interval598080 : Range fixed 598080 128 := verified_hot (by decide +kernel)
private theorem interval598208 : Range fixed 598208 128 := verified_hot (by decide +kernel)

theorem page581 : Range fixed 597312 1024 :=
  (((interval597312.append interval597440).append (interval597568.append interval597696)).append ((interval597824.append interval597952).append (interval598080.append interval598208)))

end Sic4.Anchor.Replay.GraphTrace
