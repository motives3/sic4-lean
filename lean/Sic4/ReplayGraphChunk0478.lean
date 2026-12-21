import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 491841 through 492864. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval491840 : Range fixed 491840 128 := verified_hot (by decide +kernel)
private theorem interval491968 : Range fixed 491968 128 := verified_hot (by decide +kernel)
private theorem interval492096 : Range fixed 492096 128 := verified_hot (by decide +kernel)
private theorem interval492224 : Range fixed 492224 128 := verified_hot (by decide +kernel)
private theorem interval492352 : Range fixed 492352 128 := verified_hot (by decide +kernel)
private theorem interval492480 : Range fixed 492480 128 := verified_hot (by decide +kernel)
private theorem interval492608 : Range fixed 492608 128 := verified_hot (by decide +kernel)
private theorem interval492736 : Range fixed 492736 128 := verified_hot (by decide +kernel)

theorem page478 : Range fixed 491840 1024 :=
  (((interval491840.append interval491968).append (interval492096.append interval492224)).append ((interval492352.append interval492480).append (interval492608.append interval492736)))

end Sic4.Anchor.Replay.GraphTrace
