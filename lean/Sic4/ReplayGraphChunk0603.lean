import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 619841 through 620864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval619840 : Range fixed 619840 128 := verified_hot (by decide +kernel)
private theorem interval619968 : Range fixed 619968 128 := verified_hot (by decide +kernel)
private theorem interval620096 : Range fixed 620096 128 := verified_hot (by decide +kernel)
private theorem interval620224 : Range fixed 620224 128 := verified_hot (by decide +kernel)
private theorem interval620352 : Range fixed 620352 128 := verified_hot (by decide +kernel)
private theorem interval620480 : Range fixed 620480 128 := verified_hot (by decide +kernel)
private theorem interval620608 : Range fixed 620608 128 := verified_hot (by decide +kernel)
private theorem interval620736 : Range fixed 620736 128 := verified_hot (by decide +kernel)

theorem page603 : Range fixed 619840 1024 :=
  (((interval619840.append interval619968).append (interval620096.append interval620224)).append ((interval620352.append interval620480).append (interval620608.append interval620736)))

end Sic4.Anchor.Replay.GraphTrace
