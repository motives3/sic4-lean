import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 675137 through 676160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval675136 : Range fixed 675136 128 := verified_hot (by decide +kernel)
private theorem interval675264 : Range fixed 675264 128 := verified_hot (by decide +kernel)
private theorem interval675392 : Range fixed 675392 128 := verified_hot (by decide +kernel)
private theorem interval675520 : Range fixed 675520 128 := verified_hot (by decide +kernel)
private theorem interval675648 : Range fixed 675648 128 := verified_hot (by decide +kernel)
private theorem interval675776 : Range fixed 675776 128 := verified_hot (by decide +kernel)
private theorem interval675904 : Range fixed 675904 128 := verified_hot (by decide +kernel)
private theorem interval676032 : Range fixed 676032 128 := verified_hot (by decide +kernel)

theorem page657 : Range fixed 675136 1024 :=
  (((interval675136.append interval675264).append (interval675392.append interval675520)).append ((interval675648.append interval675776).append (interval675904.append interval676032)))

end Sic4.Anchor.Replay.GraphTrace
