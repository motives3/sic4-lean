import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 779585 through 780608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval779584 : Range fixed 779584 128 := verified_hot (by decide +kernel)
private theorem interval779712 : Range fixed 779712 128 := verified_hot (by decide +kernel)
private theorem interval779840 : Range fixed 779840 128 := verified_hot (by decide +kernel)
private theorem interval779968 : Range fixed 779968 128 := verified_hot (by decide +kernel)
private theorem interval780096 : Range fixed 780096 128 := verified_hot (by decide +kernel)
private theorem interval780224 : Range fixed 780224 128 := verified_hot (by decide +kernel)
private theorem interval780352 : Range fixed 780352 128 := verified_hot (by decide +kernel)
private theorem interval780480 : Range fixed 780480 128 := verified_hot (by decide +kernel)

theorem page759 : Range fixed 779584 1024 :=
  (((interval779584.append interval779712).append (interval779840.append interval779968)).append ((interval780096.append interval780224).append (interval780352.append interval780480)))

end Sic4.Anchor.Replay.GraphTrace
