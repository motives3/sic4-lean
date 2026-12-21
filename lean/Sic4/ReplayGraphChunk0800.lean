import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 821569 through 822592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval821568 : Range fixed 821568 128 := verified_hot (by decide +kernel)
private theorem interval821696 : Range fixed 821696 128 := verified_hot (by decide +kernel)
private theorem interval821824 : Range fixed 821824 128 := verified_hot (by decide +kernel)
private theorem interval821952 : Range fixed 821952 128 := verified_hot (by decide +kernel)
private theorem interval822080 : Range fixed 822080 128 := verified_hot (by decide +kernel)
private theorem interval822208 : Range fixed 822208 128 := verified_hot (by decide +kernel)
private theorem interval822336 : Range fixed 822336 128 := verified_hot (by decide +kernel)
private theorem interval822464 : Range fixed 822464 128 := verified_hot (by decide +kernel)

theorem page800 : Range fixed 821568 1024 :=
  (((interval821568.append interval821696).append (interval821824.append interval821952)).append ((interval822080.append interval822208).append (interval822336.append interval822464)))

end Sic4.Anchor.Replay.GraphTrace
