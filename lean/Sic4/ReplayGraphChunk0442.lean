import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 454977 through 456000. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval454976 : Range fixed 454976 128 := verified_hot (by decide +kernel)
private theorem interval455104 : Range fixed 455104 128 := verified_hot (by decide +kernel)
private theorem interval455232 : Range fixed 455232 128 := verified_hot (by decide +kernel)
private theorem interval455360 : Range fixed 455360 128 := verified_hot (by decide +kernel)
private theorem interval455488 : Range fixed 455488 128 := verified_hot (by decide +kernel)
private theorem interval455616 : Range fixed 455616 128 := verified_hot (by decide +kernel)
private theorem interval455744 : Range fixed 455744 128 := verified_hot (by decide +kernel)
private theorem interval455872 : Range fixed 455872 128 := verified_hot (by decide +kernel)

theorem page442 : Range fixed 454976 1024 :=
  (((interval454976.append interval455104).append (interval455232.append interval455360)).append ((interval455488.append interval455616).append (interval455744.append interval455872)))

end Sic4.Anchor.Replay.GraphTrace
