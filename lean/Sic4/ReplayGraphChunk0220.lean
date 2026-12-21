import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 227649 through 228672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval227648 : Range fixed 227648 128 := verified_hot (by decide +kernel)
private theorem interval227776 : Range fixed 227776 128 := verified_hot (by decide +kernel)
private theorem interval227904 : Range fixed 227904 128 := verified_hot (by decide +kernel)
private theorem interval228032 : Range fixed 228032 128 := verified_hot (by decide +kernel)
private theorem interval228160 : Range fixed 228160 128 := verified_hot (by decide +kernel)
private theorem interval228288 : Range fixed 228288 128 := verified_hot (by decide +kernel)
private theorem interval228416 : Range fixed 228416 128 := verified_hot (by decide +kernel)
private theorem interval228544 : Range fixed 228544 128 := verified_hot (by decide +kernel)

theorem page220 : Range fixed 227648 1024 :=
  (((interval227648.append interval227776).append (interval227904.append interval228032)).append ((interval228160.append interval228288).append (interval228416.append interval228544)))

end Sic4.Anchor.Replay.GraphTrace
