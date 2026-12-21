import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 866625 through 867648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval866624 : Range fixed 866624 128 := verified_hot (by decide +kernel)
private theorem interval866752 : Range fixed 866752 128 := verified_hot (by decide +kernel)
private theorem interval866880 : Range fixed 866880 128 := verified_hot (by decide +kernel)
private theorem interval867008 : Range fixed 867008 128 := verified_hot (by decide +kernel)
private theorem interval867136 : Range fixed 867136 128 := verified_hot (by decide +kernel)
private theorem interval867264 : Range fixed 867264 128 := verified_hot (by decide +kernel)
private theorem interval867392 : Range fixed 867392 128 := verified_hot (by decide +kernel)
private theorem interval867520 : Range fixed 867520 128 := verified_hot (by decide +kernel)

theorem page844 : Range fixed 866624 1024 :=
  (((interval866624.append interval866752).append (interval866880.append interval867008)).append ((interval867136.append interval867264).append (interval867392.append interval867520)))

end Sic4.Anchor.Replay.GraphTrace
