import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 605505 through 606528. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval605504 : Range fixed 605504 128 := verified_hot (by decide +kernel)
private theorem interval605632 : Range fixed 605632 128 := verified_hot (by decide +kernel)
private theorem interval605760 : Range fixed 605760 128 := verified_hot (by decide +kernel)
private theorem interval605888 : Range fixed 605888 128 := verified_hot (by decide +kernel)
private theorem interval606016 : Range fixed 606016 128 := verified_hot (by decide +kernel)
private theorem interval606144 : Range fixed 606144 128 := verified_hot (by decide +kernel)
private theorem interval606272 : Range fixed 606272 128 := verified_hot (by decide +kernel)
private theorem interval606400 : Range fixed 606400 128 := verified_hot (by decide +kernel)

theorem page589 : Range fixed 605504 1024 :=
  (((interval605504.append interval605632).append (interval605760.append interval605888)).append ((interval606016.append interval606144).append (interval606272.append interval606400)))

end Sic4.Anchor.Replay.GraphTrace
