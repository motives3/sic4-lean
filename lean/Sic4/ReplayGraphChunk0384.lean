import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 395585 through 396608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval395584 : Range fixed 395584 128 := verified_hot (by decide +kernel)
private theorem interval395712 : Range fixed 395712 128 := verified_hot (by decide +kernel)
private theorem interval395840 : Range fixed 395840 128 := verified_hot (by decide +kernel)
private theorem interval395968 : Range fixed 395968 128 := verified_hot (by decide +kernel)
private theorem interval396096 : Range fixed 396096 128 := verified_hot (by decide +kernel)
private theorem interval396224 : Range fixed 396224 128 := verified_hot (by decide +kernel)
private theorem interval396352 : Range fixed 396352 128 := verified_hot (by decide +kernel)
private theorem interval396480 : Range fixed 396480 128 := verified_hot (by decide +kernel)

theorem page384 : Range fixed 395584 1024 :=
  (((interval395584.append interval395712).append (interval395840.append interval395968)).append ((interval396096.append interval396224).append (interval396352.append interval396480)))

end Sic4.Anchor.Replay.GraphTrace
