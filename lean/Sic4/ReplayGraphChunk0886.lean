import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 909633 through 910656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval909632 : Range fixed 909632 128 := verified_hot (by decide +kernel)
private theorem interval909760 : Range fixed 909760 128 := verified_hot (by decide +kernel)
private theorem interval909888 : Range fixed 909888 128 := verified_hot (by decide +kernel)
private theorem interval910016 : Range fixed 910016 128 := verified_hot (by decide +kernel)
private theorem interval910144 : Range fixed 910144 128 := verified_hot (by decide +kernel)
private theorem interval910272 : Range fixed 910272 128 := verified_hot (by decide +kernel)
private theorem interval910400 : Range fixed 910400 128 := verified_hot (by decide +kernel)
private theorem interval910528 : Range fixed 910528 128 := verified_hot (by decide +kernel)

theorem page886 : Range fixed 909632 1024 :=
  (((interval909632.append interval909760).append (interval909888.append interval910016)).append ((interval910144.append interval910272).append (interval910400.append interval910528)))

end Sic4.Anchor.Replay.GraphTrace
