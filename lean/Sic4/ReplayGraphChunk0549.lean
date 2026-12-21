import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 564545 through 565568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval564544 : Range fixed 564544 128 := verified_hot (by decide +kernel)
private theorem interval564672 : Range fixed 564672 128 := verified_hot (by decide +kernel)
private theorem interval564800 : Range fixed 564800 128 := verified_hot (by decide +kernel)
private theorem interval564928 : Range fixed 564928 128 := verified_hot (by decide +kernel)
private theorem interval565056 : Range fixed 565056 128 := verified_hot (by decide +kernel)
private theorem interval565184 : Range fixed 565184 128 := verified_hot (by decide +kernel)
private theorem interval565312 : Range fixed 565312 128 := verified_hot (by decide +kernel)
private theorem interval565440 : Range fixed 565440 128 := verified_hot (by decide +kernel)

theorem page549 : Range fixed 564544 1024 :=
  (((interval564544.append interval564672).append (interval564800.append interval564928)).append ((interval565056.append interval565184).append (interval565312.append interval565440)))

end Sic4.Anchor.Replay.GraphTrace
