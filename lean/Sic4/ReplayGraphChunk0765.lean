import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 785729 through 786752. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval785728 : Range fixed 785728 128 := verified_hot (by decide +kernel)
private theorem interval785856 : Range fixed 785856 128 := verified_hot (by decide +kernel)
private theorem interval785984 : Range fixed 785984 128 := verified_hot (by decide +kernel)
private theorem interval786112 : Range fixed 786112 128 := verified_hot (by decide +kernel)
private theorem interval786240 : Range fixed 786240 128 := verified_hot (by decide +kernel)
private theorem interval786368 : Range fixed 786368 128 := verified_hot (by decide +kernel)
private theorem interval786496 : Range fixed 786496 128 := verified_hot (by decide +kernel)
private theorem interval786624 : Range fixed 786624 128 := verified_hot (by decide +kernel)

theorem page765 : Range fixed 785728 1024 :=
  (((interval785728.append interval785856).append (interval785984.append interval786112)).append ((interval786240.append interval786368).append (interval786496.append interval786624)))

end Sic4.Anchor.Replay.GraphTrace
