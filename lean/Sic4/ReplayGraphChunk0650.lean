import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 667969 through 668992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval667968 : Range fixed 667968 128 := verified_hot (by decide +kernel)
private theorem interval668096 : Range fixed 668096 128 := verified_hot (by decide +kernel)
private theorem interval668224 : Range fixed 668224 128 := verified_hot (by decide +kernel)
private theorem interval668352 : Range fixed 668352 128 := verified_hot (by decide +kernel)
private theorem interval668480 : Range fixed 668480 128 := verified_hot (by decide +kernel)
private theorem interval668608 : Range fixed 668608 128 := verified_hot (by decide +kernel)
private theorem interval668736 : Range fixed 668736 128 := verified_hot (by decide +kernel)
private theorem interval668864 : Range fixed 668864 128 := verified_hot (by decide +kernel)

theorem page650 : Range fixed 667968 1024 :=
  (((interval667968.append interval668096).append (interval668224.append interval668352)).append ((interval668480.append interval668608).append (interval668736.append interval668864)))

end Sic4.Anchor.Replay.GraphTrace
