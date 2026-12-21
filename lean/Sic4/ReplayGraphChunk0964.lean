import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 989505 through 990528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval989504 : Range fixed 989504 128 := verified_hot (by decide +kernel)
private theorem interval989632 : Range fixed 989632 128 := verified_hot (by decide +kernel)
private theorem interval989760 : Range fixed 989760 128 := verified_hot (by decide +kernel)
private theorem interval989888 : Range fixed 989888 128 := verified_hot (by decide +kernel)
private theorem interval990016 : Range fixed 990016 128 := verified_hot (by decide +kernel)
private theorem interval990144 : Range fixed 990144 128 := verified_hot (by decide +kernel)
private theorem interval990272 : Range fixed 990272 128 := verified_hot (by decide +kernel)
private theorem interval990400 : Range fixed 990400 128 := verified_hot (by decide +kernel)

theorem page964 : Range fixed 989504 1024 :=
  (((interval989504.append interval989632).append (interval989760.append interval989888)).append ((interval990016.append interval990144).append (interval990272.append interval990400)))

end Sic4.Anchor.Replay.GraphTrace
