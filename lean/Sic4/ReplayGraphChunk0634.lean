import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 651585 through 652608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval651584 : Range fixed 651584 128 := verified_hot (by decide +kernel)
private theorem interval651712 : Range fixed 651712 128 := verified_hot (by decide +kernel)
private theorem interval651840 : Range fixed 651840 128 := verified_hot (by decide +kernel)
private theorem interval651968 : Range fixed 651968 128 := verified_hot (by decide +kernel)
private theorem interval652096 : Range fixed 652096 128 := verified_hot (by decide +kernel)
private theorem interval652224 : Range fixed 652224 128 := verified_hot (by decide +kernel)
private theorem interval652352 : Range fixed 652352 128 := verified_hot (by decide +kernel)
private theorem interval652480 : Range fixed 652480 128 := verified_hot (by decide +kernel)

theorem page634 : Range fixed 651584 1024 :=
  (((interval651584.append interval651712).append (interval651840.append interval651968)).append ((interval652096.append interval652224).append (interval652352.append interval652480)))

end Sic4.Anchor.Replay.GraphTrace
