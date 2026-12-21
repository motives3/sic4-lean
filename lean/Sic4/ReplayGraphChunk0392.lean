import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 403777 through 404800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval403776 : Range fixed 403776 128 := verified_hot (by decide +kernel)
private theorem interval403904 : Range fixed 403904 128 := verified_hot (by decide +kernel)
private theorem interval404032 : Range fixed 404032 128 := verified_hot (by decide +kernel)
private theorem interval404160 : Range fixed 404160 128 := verified_hot (by decide +kernel)
private theorem interval404288 : Range fixed 404288 128 := verified_hot (by decide +kernel)
private theorem interval404416 : Range fixed 404416 128 := verified_hot (by decide +kernel)
private theorem interval404544 : Range fixed 404544 128 := verified_hot (by decide +kernel)
private theorem interval404672 : Range fixed 404672 128 := verified_hot (by decide +kernel)

theorem page392 : Range fixed 403776 1024 :=
  (((interval403776.append interval403904).append (interval404032.append interval404160)).append ((interval404288.append interval404416).append (interval404544.append interval404672)))

end Sic4.Anchor.Replay.GraphTrace
