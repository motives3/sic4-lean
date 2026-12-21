import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1063233 through 1064256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1063232 : Range fixed 1063232 128 := verified_hot (by decide +kernel)
private theorem interval1063360 : Range fixed 1063360 128 := verified_hot (by decide +kernel)
private theorem interval1063488 : Range fixed 1063488 128 := verified_hot (by decide +kernel)
private theorem interval1063616 : Range fixed 1063616 128 := verified_hot (by decide +kernel)
private theorem interval1063744 : Range fixed 1063744 128 := verified_hot (by decide +kernel)
private theorem interval1063872 : Range fixed 1063872 128 := verified_hot (by decide +kernel)
private theorem interval1064000 : Range fixed 1064000 128 := verified_hot (by decide +kernel)
private theorem interval1064128 : Range fixed 1064128 128 := verified_hot (by decide +kernel)

theorem page1036 : Range fixed 1063232 1024 :=
  (((interval1063232.append interval1063360).append (interval1063488.append interval1063616)).append ((interval1063744.append interval1063872).append (interval1064000.append interval1064128)))

end Sic4.Anchor.Replay.GraphTrace
