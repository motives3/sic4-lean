import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 375105 through 376128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval375104 : Range fixed 375104 128 := verified_hot (by decide +kernel)
private theorem interval375232 : Range fixed 375232 128 := verified_hot (by decide +kernel)
private theorem interval375360 : Range fixed 375360 128 := verified_hot (by decide +kernel)
private theorem interval375488 : Range fixed 375488 128 := verified_hot (by decide +kernel)
private theorem interval375616 : Range fixed 375616 128 := verified_hot (by decide +kernel)
private theorem interval375744 : Range fixed 375744 128 := verified_hot (by decide +kernel)
private theorem interval375872 : Range fixed 375872 128 := verified_hot (by decide +kernel)
private theorem interval376000 : Range fixed 376000 128 := verified_hot (by decide +kernel)

theorem page364 : Range fixed 375104 1024 :=
  (((interval375104.append interval375232).append (interval375360.append interval375488)).append ((interval375616.append interval375744).append (interval375872.append interval376000)))

end Sic4.Anchor.Replay.GraphTrace
