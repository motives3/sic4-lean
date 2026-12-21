import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 698689 through 699712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval698688 : Range fixed 698688 128 := verified_hot (by decide +kernel)
private theorem interval698816 : Range fixed 698816 128 := verified_hot (by decide +kernel)
private theorem interval698944 : Range fixed 698944 128 := verified_hot (by decide +kernel)
private theorem interval699072 : Range fixed 699072 128 := verified_hot (by decide +kernel)
private theorem interval699200 : Range fixed 699200 128 := verified_hot (by decide +kernel)
private theorem interval699328 : Range fixed 699328 128 := verified_hot (by decide +kernel)
private theorem interval699456 : Range fixed 699456 128 := verified_hot (by decide +kernel)
private theorem interval699584 : Range fixed 699584 128 := verified_hot (by decide +kernel)

theorem page680 : Range fixed 698688 1024 :=
  (((interval698688.append interval698816).append (interval698944.append interval699072)).append ((interval699200.append interval699328).append (interval699456.append interval699584)))

end Sic4.Anchor.Replay.GraphTrace
