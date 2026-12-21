import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 158017 through 159040. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval158016 : Range fixed 158016 128 := verified_hot (by decide +kernel)
private theorem interval158144 : Range fixed 158144 128 := verified_hot (by decide +kernel)
private theorem interval158272 : Range fixed 158272 128 := verified_hot (by decide +kernel)
private theorem interval158400 : Range fixed 158400 128 := verified_hot (by decide +kernel)
private theorem interval158528 : Range fixed 158528 128 := verified_hot (by decide +kernel)
private theorem interval158656 : Range fixed 158656 128 := verified_hot (by decide +kernel)
private theorem interval158784 : Range fixed 158784 128 := verified_hot (by decide +kernel)
private theorem interval158912 : Range fixed 158912 128 := verified_hot (by decide +kernel)

theorem page152 : Range fixed 158016 1024 :=
  (((interval158016.append interval158144).append (interval158272.append interval158400)).append ((interval158528.append interval158656).append (interval158784.append interval158912)))

end Sic4.Anchor.Replay.GraphTrace
