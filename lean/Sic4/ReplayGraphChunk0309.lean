import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 318785 through 319808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval318784 : Range fixed 318784 128 := verified_hot (by decide +kernel)
private theorem interval318912 : Range fixed 318912 128 := verified_hot (by decide +kernel)
private theorem interval319040 : Range fixed 319040 128 := verified_hot (by decide +kernel)
private theorem interval319168 : Range fixed 319168 128 := verified_hot (by decide +kernel)
private theorem interval319296 : Range fixed 319296 128 := verified_hot (by decide +kernel)
private theorem interval319424 : Range fixed 319424 128 := verified_hot (by decide +kernel)
private theorem interval319552 : Range fixed 319552 128 := verified_hot (by decide +kernel)
private theorem interval319680 : Range fixed 319680 128 := verified_hot (by decide +kernel)

theorem page309 : Range fixed 318784 1024 :=
  (((interval318784.append interval318912).append (interval319040.append interval319168)).append ((interval319296.append interval319424).append (interval319552.append interval319680)))

end Sic4.Anchor.Replay.GraphTrace
