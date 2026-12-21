import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1043777 through 1044800. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1043776 : Range fixed 1043776 128 := verified_hot (by decide +kernel)
private theorem interval1043904 : Range fixed 1043904 128 := verified_hot (by decide +kernel)
private theorem interval1044032 : Range fixed 1044032 128 := verified_hot (by decide +kernel)
private theorem interval1044160 : Range fixed 1044160 128 := verified_hot (by decide +kernel)
private theorem interval1044288 : Range fixed 1044288 128 := verified_hot (by decide +kernel)
private theorem interval1044416 : Range fixed 1044416 128 := verified_hot (by decide +kernel)
private theorem interval1044544 : Range fixed 1044544 128 := verified_hot (by decide +kernel)
private theorem interval1044672 : Range fixed 1044672 128 := verified_hot (by decide +kernel)

theorem page1017 : Range fixed 1043776 1024 :=
  (((interval1043776.append interval1043904).append (interval1044032.append interval1044160)).append ((interval1044288.append interval1044416).append (interval1044544.append interval1044672)))

end Sic4.Anchor.Replay.GraphTrace
