import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 679233 through 680256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval679232 : Range fixed 679232 128 := verified_hot (by decide +kernel)
private theorem interval679360 : Range fixed 679360 128 := verified_hot (by decide +kernel)
private theorem interval679488 : Range fixed 679488 128 := verified_hot (by decide +kernel)
private theorem interval679616 : Range fixed 679616 128 := verified_hot (by decide +kernel)
private theorem interval679744 : Range fixed 679744 128 := verified_hot (by decide +kernel)
private theorem interval679872 : Range fixed 679872 128 := verified_hot (by decide +kernel)
private theorem interval680000 : Range fixed 680000 128 := verified_hot (by decide +kernel)
private theorem interval680128 : Range fixed 680128 128 := verified_hot (by decide +kernel)

theorem page661 : Range fixed 679232 1024 :=
  (((interval679232.append interval679360).append (interval679488.append interval679616)).append ((interval679744.append interval679872).append (interval680000.append interval680128)))

end Sic4.Anchor.Replay.GraphTrace
