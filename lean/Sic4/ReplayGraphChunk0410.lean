import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 422209 through 423232. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval422208 : Range fixed 422208 128 := verified_hot (by decide +kernel)
private theorem interval422336 : Range fixed 422336 128 := verified_hot (by decide +kernel)
private theorem interval422464 : Range fixed 422464 128 := verified_hot (by decide +kernel)
private theorem interval422592 : Range fixed 422592 128 := verified_hot (by decide +kernel)
private theorem interval422720 : Range fixed 422720 128 := verified_hot (by decide +kernel)
private theorem interval422848 : Range fixed 422848 128 := verified_hot (by decide +kernel)
private theorem interval422976 : Range fixed 422976 128 := verified_hot (by decide +kernel)
private theorem interval423104 : Range fixed 423104 128 := verified_hot (by decide +kernel)

theorem page410 : Range fixed 422208 1024 :=
  (((interval422208.append interval422336).append (interval422464.append interval422592)).append ((interval422720.append interval422848).append (interval422976.append interval423104)))

end Sic4.Anchor.Replay.GraphTrace
