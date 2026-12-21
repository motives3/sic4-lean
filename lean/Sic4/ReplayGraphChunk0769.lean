import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 789825 through 790848. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval789824 : Range fixed 789824 128 := verified_hot (by decide +kernel)
private theorem interval789952 : Range fixed 789952 128 := verified_hot (by decide +kernel)
private theorem interval790080 : Range fixed 790080 128 := verified_hot (by decide +kernel)
private theorem interval790208 : Range fixed 790208 128 := verified_hot (by decide +kernel)
private theorem interval790336 : Range fixed 790336 128 := verified_hot (by decide +kernel)
private theorem interval790464 : Range fixed 790464 128 := verified_hot (by decide +kernel)
private theorem interval790592 : Range fixed 790592 128 := verified_hot (by decide +kernel)
private theorem interval790720 : Range fixed 790720 128 := verified_hot (by decide +kernel)

theorem page769 : Range fixed 789824 1024 :=
  (((interval789824.append interval789952).append (interval790080.append interval790208)).append ((interval790336.append interval790464).append (interval790592.append interval790720)))

end Sic4.Anchor.Replay.GraphTrace
