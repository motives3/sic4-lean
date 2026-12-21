import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 915777 through 916800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval915776 : Range fixed 915776 128 := verified_hot (by decide +kernel)
private theorem interval915904 : Range fixed 915904 128 := verified_hot (by decide +kernel)
private theorem interval916032 : Range fixed 916032 128 := verified_hot (by decide +kernel)
private theorem interval916160 : Range fixed 916160 128 := verified_hot (by decide +kernel)
private theorem interval916288 : Range fixed 916288 128 := verified_hot (by decide +kernel)
private theorem interval916416 : Range fixed 916416 128 := verified_hot (by decide +kernel)
private theorem interval916544 : Range fixed 916544 128 := verified_hot (by decide +kernel)
private theorem interval916672 : Range fixed 916672 128 := verified_hot (by decide +kernel)

theorem page892 : Range fixed 915776 1024 :=
  (((interval915776.append interval915904).append (interval916032.append interval916160)).append ((interval916288.append interval916416).append (interval916544.append interval916672)))

end Sic4.Anchor.Replay.GraphTrace
