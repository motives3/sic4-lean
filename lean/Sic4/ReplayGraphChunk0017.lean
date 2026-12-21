import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 19777 through 20800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval19776 : Range fixed 19776 128 := verified_hot (by decide +kernel)
private theorem interval19904 : Range fixed 19904 128 := verified_hot (by decide +kernel)
private theorem interval20032 : Range fixed 20032 128 := verified_hot (by decide +kernel)
private theorem interval20160 : Range fixed 20160 128 := verified_hot (by decide +kernel)
private theorem interval20288 : Range fixed 20288 128 := verified_hot (by decide +kernel)
private theorem interval20416 : Range fixed 20416 128 := verified_hot (by decide +kernel)
private theorem interval20544 : Range fixed 20544 128 := verified_hot (by decide +kernel)
private theorem interval20672 : Range fixed 20672 128 := verified_hot (by decide +kernel)

theorem page17 : Range fixed 19776 1024 :=
  (((interval19776.append interval19904).append (interval20032.append interval20160)).append ((interval20288.append interval20416).append (interval20544.append interval20672)))

end Sic4.Anchor.Replay.GraphTrace
