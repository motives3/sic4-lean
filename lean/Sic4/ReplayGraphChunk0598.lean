import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 614721 through 615744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval614720 : Range fixed 614720 128 := verified_hot (by decide +kernel)
private theorem interval614848 : Range fixed 614848 128 := verified_hot (by decide +kernel)
private theorem interval614976 : Range fixed 614976 128 := verified_hot (by decide +kernel)
private theorem interval615104 : Range fixed 615104 128 := verified_hot (by decide +kernel)
private theorem interval615232 : Range fixed 615232 128 := verified_hot (by decide +kernel)
private theorem interval615360 : Range fixed 615360 128 := verified_hot (by decide +kernel)
private theorem interval615488 : Range fixed 615488 128 := verified_hot (by decide +kernel)
private theorem interval615616 : Range fixed 615616 128 := verified_hot (by decide +kernel)

theorem page598 : Range fixed 614720 1024 :=
  (((interval614720.append interval614848).append (interval614976.append interval615104)).append ((interval615232.append interval615360).append (interval615488.append interval615616)))

end Sic4.Anchor.Replay.GraphTrace
