import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 685377 through 686400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval685376 : Range fixed 685376 128 := verified_hot (by decide +kernel)
private theorem interval685504 : Range fixed 685504 128 := verified_hot (by decide +kernel)
private theorem interval685632 : Range fixed 685632 128 := verified_hot (by decide +kernel)
private theorem interval685760 : Range fixed 685760 128 := verified_hot (by decide +kernel)
private theorem interval685888 : Range fixed 685888 128 := verified_hot (by decide +kernel)
private theorem interval686016 : Range fixed 686016 128 := verified_hot (by decide +kernel)
private theorem interval686144 : Range fixed 686144 128 := verified_hot (by decide +kernel)
private theorem interval686272 : Range fixed 686272 128 := verified_hot (by decide +kernel)

theorem page667 : Range fixed 685376 1024 :=
  (((interval685376.append interval685504).append (interval685632.append interval685760)).append ((interval685888.append interval686016).append (interval686144.append interval686272)))

end Sic4.Anchor.Replay.GraphTrace
