import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 794945 through 795968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval794944 : Range fixed 794944 128 := verified_hot (by decide +kernel)
private theorem interval795072 : Range fixed 795072 128 := verified_hot (by decide +kernel)
private theorem interval795200 : Range fixed 795200 128 := verified_hot (by decide +kernel)
private theorem interval795328 : Range fixed 795328 128 := verified_hot (by decide +kernel)
private theorem interval795456 : Range fixed 795456 128 := verified_hot (by decide +kernel)
private theorem interval795584 : Range fixed 795584 128 := verified_hot (by decide +kernel)
private theorem interval795712 : Range fixed 795712 128 := verified_hot (by decide +kernel)
private theorem interval795840 : Range fixed 795840 128 := verified_hot (by decide +kernel)

theorem page774 : Range fixed 794944 1024 :=
  (((interval794944.append interval795072).append (interval795200.append interval795328)).append ((interval795456.append interval795584).append (interval795712.append interval795840)))

end Sic4.Anchor.Replay.GraphTrace
