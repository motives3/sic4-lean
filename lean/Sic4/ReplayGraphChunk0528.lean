import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 543041 through 544064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval543040 : Range fixed 543040 128 := verified_hot (by decide +kernel)
private theorem interval543168 : Range fixed 543168 128 := verified_hot (by decide +kernel)
private theorem interval543296 : Range fixed 543296 128 := verified_hot (by decide +kernel)
private theorem interval543424 : Range fixed 543424 128 := verified_hot (by decide +kernel)
private theorem interval543552 : Range fixed 543552 128 := verified_hot (by decide +kernel)
private theorem interval543680 : Range fixed 543680 128 := verified_hot (by decide +kernel)
private theorem interval543808 : Range fixed 543808 128 := verified_hot (by decide +kernel)
private theorem interval543936 : Range fixed 543936 128 := verified_hot (by decide +kernel)

theorem page528 : Range fixed 543040 1024 :=
  (((interval543040.append interval543168).append (interval543296.append interval543424)).append ((interval543552.append interval543680).append (interval543808.append interval543936)))

end Sic4.Anchor.Replay.GraphTrace
