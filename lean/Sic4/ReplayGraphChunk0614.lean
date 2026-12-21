import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 631105 through 632128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval631104 : Range fixed 631104 128 := verified_hot (by decide +kernel)
private theorem interval631232 : Range fixed 631232 128 := verified_hot (by decide +kernel)
private theorem interval631360 : Range fixed 631360 128 := verified_hot (by decide +kernel)
private theorem interval631488 : Range fixed 631488 128 := verified_hot (by decide +kernel)
private theorem interval631616 : Range fixed 631616 128 := verified_hot (by decide +kernel)
private theorem interval631744 : Range fixed 631744 128 := verified_hot (by decide +kernel)
private theorem interval631872 : Range fixed 631872 128 := verified_hot (by decide +kernel)
private theorem interval632000 : Range fixed 632000 128 := verified_hot (by decide +kernel)

theorem page614 : Range fixed 631104 1024 :=
  (((interval631104.append interval631232).append (interval631360.append interval631488)).append ((interval631616.append interval631744).append (interval631872.append interval632000)))

end Sic4.Anchor.Replay.GraphTrace
