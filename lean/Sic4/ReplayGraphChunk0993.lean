import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1019201 through 1020224. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1019200 : Range fixed 1019200 128 := verified_hot (by decide +kernel)
private theorem interval1019328 : Range fixed 1019328 128 := verified_hot (by decide +kernel)
private theorem interval1019456 : Range fixed 1019456 128 := verified_hot (by decide +kernel)
private theorem interval1019584 : Range fixed 1019584 128 := verified_hot (by decide +kernel)
private theorem interval1019712 : Range fixed 1019712 128 := verified_hot (by decide +kernel)
private theorem interval1019840 : Range fixed 1019840 128 := verified_hot (by decide +kernel)
private theorem interval1019968 : Range fixed 1019968 128 := verified_hot (by decide +kernel)
private theorem interval1020096 : Range fixed 1020096 128 := verified_hot (by decide +kernel)

theorem page993 : Range fixed 1019200 1024 :=
  (((interval1019200.append interval1019328).append (interval1019456.append interval1019584)).append ((interval1019712.append interval1019840).append (interval1019968.append interval1020096)))

end Sic4.Anchor.Replay.GraphTrace
