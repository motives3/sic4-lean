import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 311617 through 312640. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval311616 : Range fixed 311616 128 := verified_hot (by decide +kernel)
private theorem interval311744 : Range fixed 311744 128 := verified_hot (by decide +kernel)
private theorem interval311872 : Range fixed 311872 128 := verified_hot (by decide +kernel)
private theorem interval312000 : Range fixed 312000 128 := verified_hot (by decide +kernel)
private theorem interval312128 : Range fixed 312128 128 := verified_hot (by decide +kernel)
private theorem interval312256 : Range fixed 312256 128 := verified_hot (by decide +kernel)
private theorem interval312384 : Range fixed 312384 128 := verified_hot (by decide +kernel)
private theorem interval312512 : Range fixed 312512 128 := verified_hot (by decide +kernel)

theorem page302 : Range fixed 311616 1024 :=
  (((interval311616.append interval311744).append (interval311872.append interval312000)).append ((interval312128.append interval312256).append (interval312384.append interval312512)))

end Sic4.Anchor.Replay.GraphTrace
