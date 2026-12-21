import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 531777 through 532800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval531776 : Range fixed 531776 128 := verified_hot (by decide +kernel)
private theorem interval531904 : Range fixed 531904 128 := verified_hot (by decide +kernel)
private theorem interval532032 : Range fixed 532032 128 := verified_hot (by decide +kernel)
private theorem interval532160 : Range fixed 532160 128 := verified_hot (by decide +kernel)
private theorem interval532288 : Range fixed 532288 128 := verified_hot (by decide +kernel)
private theorem interval532416 : Range fixed 532416 128 := verified_hot (by decide +kernel)
private theorem interval532544 : Range fixed 532544 128 := verified_hot (by decide +kernel)
private theorem interval532672 : Range fixed 532672 128 := verified_hot (by decide +kernel)

theorem page517 : Range fixed 531776 1024 :=
  (((interval531776.append interval531904).append (interval532032.append interval532160)).append ((interval532288.append interval532416).append (interval532544.append interval532672)))

end Sic4.Anchor.Replay.GraphTrace
