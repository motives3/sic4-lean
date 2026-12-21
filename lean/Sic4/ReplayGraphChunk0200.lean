import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 207169 through 208192. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval207168 : Range fixed 207168 128 := verified_hot (by decide +kernel)
private theorem interval207296 : Range fixed 207296 128 := verified_hot (by decide +kernel)
private theorem interval207424 : Range fixed 207424 128 := verified_hot (by decide +kernel)
private theorem interval207552 : Range fixed 207552 128 := verified_hot (by decide +kernel)
private theorem interval207680 : Range fixed 207680 128 := verified_hot (by decide +kernel)
private theorem interval207808 : Range fixed 207808 128 := verified_hot (by decide +kernel)
private theorem interval207936 : Range fixed 207936 128 := verified_hot (by decide +kernel)
private theorem interval208064 : Range fixed 208064 128 := verified_hot (by decide +kernel)

theorem page200 : Range fixed 207168 1024 :=
  (((interval207168.append interval207296).append (interval207424.append interval207552)).append ((interval207680.append interval207808).append (interval207936.append interval208064)))

end Sic4.Anchor.Replay.GraphTrace
