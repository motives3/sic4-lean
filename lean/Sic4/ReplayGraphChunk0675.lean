import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 693569 through 694592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval693568 : Range fixed 693568 128 := verified_hot (by decide +kernel)
private theorem interval693696 : Range fixed 693696 128 := verified_hot (by decide +kernel)
private theorem interval693824 : Range fixed 693824 128 := verified_hot (by decide +kernel)
private theorem interval693952 : Range fixed 693952 128 := verified_hot (by decide +kernel)
private theorem interval694080 : Range fixed 694080 128 := verified_hot (by decide +kernel)
private theorem interval694208 : Range fixed 694208 128 := verified_hot (by decide +kernel)
private theorem interval694336 : Range fixed 694336 128 := verified_hot (by decide +kernel)
private theorem interval694464 : Range fixed 694464 128 := verified_hot (by decide +kernel)

theorem page675 : Range fixed 693568 1024 :=
  (((interval693568.append interval693696).append (interval693824.append interval693952)).append ((interval694080.append interval694208).append (interval694336.append interval694464)))

end Sic4.Anchor.Replay.GraphTrace
