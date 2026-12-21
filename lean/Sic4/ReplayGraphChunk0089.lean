import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 93505 through 94528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval93504 : Range fixed 93504 128 := verified_hot (by decide +kernel)
private theorem interval93632 : Range fixed 93632 128 := verified_hot (by decide +kernel)
private theorem interval93760 : Range fixed 93760 128 := verified_hot (by decide +kernel)
private theorem interval93888 : Range fixed 93888 128 := verified_hot (by decide +kernel)
private theorem interval94016 : Range fixed 94016 128 := verified_hot (by decide +kernel)
private theorem interval94144 : Range fixed 94144 128 := verified_hot (by decide +kernel)
private theorem interval94272 : Range fixed 94272 128 := verified_hot (by decide +kernel)
private theorem interval94400 : Range fixed 94400 128 := verified_hot (by decide +kernel)

theorem page89 : Range fixed 93504 1024 :=
  (((interval93504.append interval93632).append (interval93760.append interval93888)).append ((interval94016.append interval94144).append (interval94272.append interval94400)))

end Sic4.Anchor.Replay.GraphTrace
