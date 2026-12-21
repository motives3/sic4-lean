import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 176449 through 177472. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval176448 : Range fixed 176448 128 := verified_hot (by decide +kernel)
private theorem interval176576 : Range fixed 176576 128 := verified_hot (by decide +kernel)
private theorem interval176704 : Range fixed 176704 128 := verified_hot (by decide +kernel)
private theorem interval176832 : Range fixed 176832 128 := verified_hot (by decide +kernel)
private theorem interval176960 : Range fixed 176960 128 := verified_hot (by decide +kernel)
private theorem interval177088 : Range fixed 177088 128 := verified_hot (by decide +kernel)
private theorem interval177216 : Range fixed 177216 128 := verified_hot (by decide +kernel)
private theorem interval177344 : Range fixed 177344 128 := verified_hot (by decide +kernel)

theorem page170 : Range fixed 176448 1024 :=
  (((interval176448.append interval176576).append (interval176704.append interval176832)).append ((interval176960.append interval177088).append (interval177216.append interval177344)))

end Sic4.Anchor.Replay.GraphTrace
