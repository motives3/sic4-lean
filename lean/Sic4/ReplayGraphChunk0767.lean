import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 787777 through 788800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval787776 : Range fixed 787776 128 := verified_hot (by decide +kernel)
private theorem interval787904 : Range fixed 787904 128 := verified_hot (by decide +kernel)
private theorem interval788032 : Range fixed 788032 128 := verified_hot (by decide +kernel)
private theorem interval788160 : Range fixed 788160 128 := verified_hot (by decide +kernel)
private theorem interval788288 : Range fixed 788288 128 := verified_hot (by decide +kernel)
private theorem interval788416 : Range fixed 788416 128 := verified_hot (by decide +kernel)
private theorem interval788544 : Range fixed 788544 128 := verified_hot (by decide +kernel)
private theorem interval788672 : Range fixed 788672 128 := verified_hot (by decide +kernel)

theorem page767 : Range fixed 787776 1024 :=
  (((interval787776.append interval787904).append (interval788032.append interval788160)).append ((interval788288.append interval788416).append (interval788544.append interval788672)))

end Sic4.Anchor.Replay.GraphTrace
