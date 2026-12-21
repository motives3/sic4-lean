import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 895297 through 896320. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval895296 : Range fixed 895296 128 := verified_hot (by decide +kernel)
private theorem interval895424 : Range fixed 895424 128 := verified_hot (by decide +kernel)
private theorem interval895552 : Range fixed 895552 128 := verified_hot (by decide +kernel)
private theorem interval895680 : Range fixed 895680 128 := verified_hot (by decide +kernel)
private theorem interval895808 : Range fixed 895808 128 := verified_hot (by decide +kernel)
private theorem interval895936 : Range fixed 895936 128 := verified_hot (by decide +kernel)
private theorem interval896064 : Range fixed 896064 128 := verified_hot (by decide +kernel)
private theorem interval896192 : Range fixed 896192 128 := verified_hot (by decide +kernel)

theorem page872 : Range fixed 895296 1024 :=
  (((interval895296.append interval895424).append (interval895552.append interval895680)).append ((interval895808.append interval895936).append (interval896064.append interval896192)))

end Sic4.Anchor.Replay.GraphTrace
