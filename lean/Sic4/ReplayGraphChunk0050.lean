import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 53569 through 54592. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval53568 : Range fixed 53568 128 := verified_hot (by decide +kernel)
private theorem interval53696 : Range fixed 53696 128 := verified_hot (by decide +kernel)
private theorem interval53824 : Range fixed 53824 128 := verified_hot (by decide +kernel)
private theorem interval53952 : Range fixed 53952 128 := verified_hot (by decide +kernel)
private theorem interval54080 : Range fixed 54080 128 := verified_hot (by decide +kernel)
private theorem interval54208 : Range fixed 54208 128 := verified_hot (by decide +kernel)
private theorem interval54336 : Range fixed 54336 128 := verified_hot (by decide +kernel)
private theorem interval54464 : Range fixed 54464 128 := verified_hot (by decide +kernel)

theorem page50 : Range fixed 53568 1024 :=
  (((interval53568.append interval53696).append (interval53824.append interval53952)).append ((interval54080.append interval54208).append (interval54336.append interval54464)))

end Sic4.Anchor.Replay.GraphTrace
