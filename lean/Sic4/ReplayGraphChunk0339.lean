import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 349505 through 350528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval349504 : Range fixed 349504 128 := verified_hot (by decide +kernel)
private theorem interval349632 : Range fixed 349632 128 := verified_hot (by decide +kernel)
private theorem interval349760 : Range fixed 349760 128 := verified_hot (by decide +kernel)
private theorem interval349888 : Range fixed 349888 128 := verified_hot (by decide +kernel)
private theorem interval350016 : Range fixed 350016 128 := verified_hot (by decide +kernel)
private theorem interval350144 : Range fixed 350144 128 := verified_hot (by decide +kernel)
private theorem interval350272 : Range fixed 350272 128 := verified_hot (by decide +kernel)
private theorem interval350400 : Range fixed 350400 128 := verified_hot (by decide +kernel)

theorem page339 : Range fixed 349504 1024 :=
  (((interval349504.append interval349632).append (interval349760.append interval349888)).append ((interval350016.append interval350144).append (interval350272.append interval350400)))

end Sic4.Anchor.Replay.GraphTrace
