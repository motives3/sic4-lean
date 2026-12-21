import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 696641 through 697664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval696640 : Range fixed 696640 128 := verified_hot (by decide +kernel)
private theorem interval696768 : Range fixed 696768 128 := verified_hot (by decide +kernel)
private theorem interval696896 : Range fixed 696896 128 := verified_hot (by decide +kernel)
private theorem interval697024 : Range fixed 697024 128 := verified_hot (by decide +kernel)
private theorem interval697152 : Range fixed 697152 128 := verified_hot (by decide +kernel)
private theorem interval697280 : Range fixed 697280 128 := verified_hot (by decide +kernel)
private theorem interval697408 : Range fixed 697408 128 := verified_hot (by decide +kernel)
private theorem interval697536 : Range fixed 697536 128 := verified_hot (by decide +kernel)

theorem page678 : Range fixed 696640 1024 :=
  (((interval696640.append interval696768).append (interval696896.append interval697024)).append ((interval697152.append interval697280).append (interval697408.append interval697536)))

end Sic4.Anchor.Replay.GraphTrace
