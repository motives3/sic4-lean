import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 633153 through 634176. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval633152 : Range fixed 633152 128 := verified_hot (by decide +kernel)
private theorem interval633280 : Range fixed 633280 128 := verified_hot (by decide +kernel)
private theorem interval633408 : Range fixed 633408 128 := verified_hot (by decide +kernel)
private theorem interval633536 : Range fixed 633536 128 := verified_hot (by decide +kernel)
private theorem interval633664 : Range fixed 633664 128 := verified_hot (by decide +kernel)
private theorem interval633792 : Range fixed 633792 128 := verified_hot (by decide +kernel)
private theorem interval633920 : Range fixed 633920 128 := verified_hot (by decide +kernel)
private theorem interval634048 : Range fixed 634048 128 := verified_hot (by decide +kernel)

theorem page616 : Range fixed 633152 1024 :=
  (((interval633152.append interval633280).append (interval633408.append interval633536)).append ((interval633664.append interval633792).append (interval633920.append interval634048)))

end Sic4.Anchor.Replay.GraphTrace
