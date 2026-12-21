import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 935233 through 936256. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval935232 : Range fixed 935232 128 := verified_hot (by decide +kernel)
private theorem interval935360 : Range fixed 935360 128 := verified_hot (by decide +kernel)
private theorem interval935488 : Range fixed 935488 128 := verified_hot (by decide +kernel)
private theorem interval935616 : Range fixed 935616 128 := verified_hot (by decide +kernel)
private theorem interval935744 : Range fixed 935744 128 := verified_hot (by decide +kernel)
private theorem interval935872 : Range fixed 935872 128 := verified_hot (by decide +kernel)
private theorem interval936000 : Range fixed 936000 128 := verified_hot (by decide +kernel)
private theorem interval936128 : Range fixed 936128 128 := verified_hot (by decide +kernel)

theorem page911 : Range fixed 935232 1024 :=
  (((interval935232.append interval935360).append (interval935488.append interval935616)).append ((interval935744.append interval935872).append (interval936000.append interval936128)))

end Sic4.Anchor.Replay.GraphTrace
