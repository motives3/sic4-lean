import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 523585 through 524608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval523584 : Range fixed 523584 128 := verified_hot (by decide +kernel)
private theorem interval523712 : Range fixed 523712 128 := verified_hot (by decide +kernel)
private theorem interval523840 : Range fixed 523840 128 := verified_hot (by decide +kernel)
private theorem interval523968 : Range fixed 523968 128 := verified_hot (by decide +kernel)
private theorem interval524096 : Range fixed 524096 128 := verified_hot (by decide +kernel)
private theorem interval524224 : Range fixed 524224 128 := verified_hot (by decide +kernel)
private theorem interval524352 : Range fixed 524352 128 := verified_hot (by decide +kernel)
private theorem interval524480 : Range fixed 524480 128 := verified_hot (by decide +kernel)

theorem page509 : Range fixed 523584 1024 :=
  (((interval523584.append interval523712).append (interval523840.append interval523968)).append ((interval524096.append interval524224).append (interval524352.append interval524480)))

end Sic4.Anchor.Replay.GraphTrace
