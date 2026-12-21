import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 26945 through 27968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval26944 : Range fixed 26944 128 := verified_hot (by decide +kernel)
private theorem interval27072 : Range fixed 27072 128 := verified_hot (by decide +kernel)
private theorem interval27200 : Range fixed 27200 128 := verified_hot (by decide +kernel)
private theorem interval27328 : Range fixed 27328 128 := verified_hot (by decide +kernel)
private theorem interval27456 : Range fixed 27456 128 := verified_hot (by decide +kernel)
private theorem interval27584 : Range fixed 27584 128 := verified_hot (by decide +kernel)
private theorem interval27712 : Range fixed 27712 128 := verified_hot (by decide +kernel)
private theorem interval27840 : Range fixed 27840 128 := verified_hot (by decide +kernel)

theorem page24 : Range fixed 26944 1024 :=
  (((interval26944.append interval27072).append (interval27200.append interval27328)).append ((interval27456.append interval27584).append (interval27712.append interval27840)))

end Sic4.Anchor.Replay.GraphTrace
