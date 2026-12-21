import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 92481 through 93504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval92480 : Range fixed 92480 128 := verified_hot (by decide +kernel)
private theorem interval92608 : Range fixed 92608 128 := verified_hot (by decide +kernel)
private theorem interval92736 : Range fixed 92736 128 := verified_hot (by decide +kernel)
private theorem interval92864 : Range fixed 92864 128 := verified_hot (by decide +kernel)
private theorem interval92992 : Range fixed 92992 128 := verified_hot (by decide +kernel)
private theorem interval93120 : Range fixed 93120 128 := verified_hot (by decide +kernel)
private theorem interval93248 : Range fixed 93248 128 := verified_hot (by decide +kernel)
private theorem interval93376 : Range fixed 93376 128 := verified_hot (by decide +kernel)

theorem page88 : Range fixed 92480 1024 :=
  (((interval92480.append interval92608).append (interval92736.append interval92864)).append ((interval92992.append interval93120).append (interval93248.append interval93376)))

end Sic4.Anchor.Replay.GraphTrace
