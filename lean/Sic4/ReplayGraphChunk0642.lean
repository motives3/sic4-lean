import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 659777 through 660800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval659776 : Range fixed 659776 128 := verified_hot (by decide +kernel)
private theorem interval659904 : Range fixed 659904 128 := verified_hot (by decide +kernel)
private theorem interval660032 : Range fixed 660032 128 := verified_hot (by decide +kernel)
private theorem interval660160 : Range fixed 660160 128 := verified_hot (by decide +kernel)
private theorem interval660288 : Range fixed 660288 128 := verified_hot (by decide +kernel)
private theorem interval660416 : Range fixed 660416 128 := verified_hot (by decide +kernel)
private theorem interval660544 : Range fixed 660544 128 := verified_hot (by decide +kernel)
private theorem interval660672 : Range fixed 660672 128 := verified_hot (by decide +kernel)

theorem page642 : Range fixed 659776 1024 :=
  (((interval659776.append interval659904).append (interval660032.append interval660160)).append ((interval660288.append interval660416).append (interval660544.append interval660672)))

end Sic4.Anchor.Replay.GraphTrace
