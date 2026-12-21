import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 666945 through 667968. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval666944 : Range fixed 666944 128 := verified_hot (by decide +kernel)
private theorem interval667072 : Range fixed 667072 128 := verified_hot (by decide +kernel)
private theorem interval667200 : Range fixed 667200 128 := verified_hot (by decide +kernel)
private theorem interval667328 : Range fixed 667328 128 := verified_hot (by decide +kernel)
private theorem interval667456 : Range fixed 667456 128 := verified_hot (by decide +kernel)
private theorem interval667584 : Range fixed 667584 128 := verified_hot (by decide +kernel)
private theorem interval667712 : Range fixed 667712 128 := verified_hot (by decide +kernel)
private theorem interval667840 : Range fixed 667840 128 := verified_hot (by decide +kernel)

theorem page649 : Range fixed 666944 1024 :=
  (((interval666944.append interval667072).append (interval667200.append interval667328)).append ((interval667456.append interval667584).append (interval667712.append interval667840)))

end Sic4.Anchor.Replay.GraphTrace
