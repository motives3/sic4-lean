import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 908609 through 909632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval908608 : Range fixed 908608 128 := verified_hot (by decide +kernel)
private theorem interval908736 : Range fixed 908736 128 := verified_hot (by decide +kernel)
private theorem interval908864 : Range fixed 908864 128 := verified_hot (by decide +kernel)
private theorem interval908992 : Range fixed 908992 128 := verified_hot (by decide +kernel)
private theorem interval909120 : Range fixed 909120 128 := verified_hot (by decide +kernel)
private theorem interval909248 : Range fixed 909248 128 := verified_hot (by decide +kernel)
private theorem interval909376 : Range fixed 909376 128 := verified_hot (by decide +kernel)
private theorem interval909504 : Range fixed 909504 128 := verified_hot (by decide +kernel)

theorem page885 : Range fixed 908608 1024 :=
  (((interval908608.append interval908736).append (interval908864.append interval908992)).append ((interval909120.append interval909248).append (interval909376.append interval909504)))

end Sic4.Anchor.Replay.GraphTrace
