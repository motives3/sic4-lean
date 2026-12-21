import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 144705 through 145728. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval144704 : Range fixed 144704 128 := verified_hot (by decide +kernel)
private theorem interval144832 : Range fixed 144832 128 := verified_hot (by decide +kernel)
private theorem interval144960 : Range fixed 144960 128 := verified_hot (by decide +kernel)
private theorem interval145088 : Range fixed 145088 128 := verified_hot (by decide +kernel)
private theorem interval145216 : Range fixed 145216 128 := verified_hot (by decide +kernel)
private theorem interval145344 : Range fixed 145344 128 := verified_hot (by decide +kernel)
private theorem interval145472 : Range fixed 145472 128 := verified_hot (by decide +kernel)
private theorem interval145600 : Range fixed 145600 128 := verified_hot (by decide +kernel)

theorem page139 : Range fixed 144704 1024 :=
  (((interval144704.append interval144832).append (interval144960.append interval145088)).append ((interval145216.append interval145344).append (interval145472.append interval145600)))

end Sic4.Anchor.Replay.GraphTrace
