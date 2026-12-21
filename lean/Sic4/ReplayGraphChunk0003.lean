import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 5441 through 6464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval5440 : Range fixed 5440 128 := verified_hot (by decide +kernel)
private theorem interval5568 : Range fixed 5568 128 := verified_hot (by decide +kernel)
private theorem interval5696 : Range fixed 5696 128 := verified_hot (by decide +kernel)
private theorem interval5824 : Range fixed 5824 128 := verified_hot (by decide +kernel)
private theorem interval5952 : Range fixed 5952 128 := verified_hot (by decide +kernel)
private theorem interval6080 : Range fixed 6080 128 := verified_hot (by decide +kernel)
private theorem interval6208 : Range fixed 6208 128 := verified_hot (by decide +kernel)
private theorem interval6336 : Range fixed 6336 128 := verified_hot (by decide +kernel)

theorem page3 : Range fixed 5440 1024 :=
  (((interval5440.append interval5568).append (interval5696.append interval5824)).append ((interval5952.append interval6080).append (interval6208.append interval6336)))

end Sic4.Anchor.Replay.GraphTrace
