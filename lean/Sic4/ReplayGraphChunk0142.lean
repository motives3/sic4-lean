import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 147777 through 148800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval147776 : Range fixed 147776 128 := verified_hot (by decide +kernel)
private theorem interval147904 : Range fixed 147904 128 := verified_hot (by decide +kernel)
private theorem interval148032 : Range fixed 148032 128 := verified_hot (by decide +kernel)
private theorem interval148160 : Range fixed 148160 128 := verified_hot (by decide +kernel)
private theorem interval148288 : Range fixed 148288 128 := verified_hot (by decide +kernel)
private theorem interval148416 : Range fixed 148416 128 := verified_hot (by decide +kernel)
private theorem interval148544 : Range fixed 148544 128 := verified_hot (by decide +kernel)
private theorem interval148672 : Range fixed 148672 128 := verified_hot (by decide +kernel)

theorem page142 : Range fixed 147776 1024 :=
  (((interval147776.append interval147904).append (interval148032.append interval148160)).append ((interval148288.append interval148416).append (interval148544.append interval148672)))

end Sic4.Anchor.Replay.GraphTrace
