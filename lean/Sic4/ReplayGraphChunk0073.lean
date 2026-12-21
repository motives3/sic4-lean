import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 77121 through 78144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval77120 : Range fixed 77120 128 := verified_hot (by decide +kernel)
private theorem interval77248 : Range fixed 77248 128 := verified_hot (by decide +kernel)
private theorem interval77376 : Range fixed 77376 128 := verified_hot (by decide +kernel)
private theorem interval77504 : Range fixed 77504 128 := verified_hot (by decide +kernel)
private theorem interval77632 : Range fixed 77632 128 := verified_hot (by decide +kernel)
private theorem interval77760 : Range fixed 77760 128 := verified_hot (by decide +kernel)
private theorem interval77888 : Range fixed 77888 128 := verified_hot (by decide +kernel)
private theorem interval78016 : Range fixed 78016 128 := verified_hot (by decide +kernel)

theorem page73 : Range fixed 77120 1024 :=
  (((interval77120.append interval77248).append (interval77376.append interval77504)).append ((interval77632.append interval77760).append (interval77888.append interval78016)))

end Sic4.Anchor.Replay.GraphTrace
