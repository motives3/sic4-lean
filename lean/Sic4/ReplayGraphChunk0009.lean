import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 11585 through 12608. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval11584 : Range fixed 11584 128 := verified_hot (by decide +kernel)
private theorem interval11712 : Range fixed 11712 128 := verified_hot (by decide +kernel)
private theorem interval11840 : Range fixed 11840 128 := verified_hot (by decide +kernel)
private theorem interval11968 : Range fixed 11968 128 := verified_hot (by decide +kernel)
private theorem interval12096 : Range fixed 12096 128 := verified_hot (by decide +kernel)
private theorem interval12224 : Range fixed 12224 128 := verified_hot (by decide +kernel)
private theorem interval12352 : Range fixed 12352 128 := verified_hot (by decide +kernel)
private theorem interval12480 : Range fixed 12480 128 := verified_hot (by decide +kernel)

theorem page9 : Range fixed 11584 1024 :=
  (((interval11584.append interval11712).append (interval11840.append interval11968)).append ((interval12096.append interval12224).append (interval12352.append interval12480)))

end Sic4.Anchor.Replay.GraphTrace
