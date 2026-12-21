import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 615745 through 616768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval615744 : Range fixed 615744 128 := verified_hot (by decide +kernel)
private theorem interval615872 : Range fixed 615872 128 := verified_hot (by decide +kernel)
private theorem interval616000 : Range fixed 616000 128 := verified_hot (by decide +kernel)
private theorem interval616128 : Range fixed 616128 128 := verified_hot (by decide +kernel)
private theorem interval616256 : Range fixed 616256 128 := verified_hot (by decide +kernel)
private theorem interval616384 : Range fixed 616384 128 := verified_hot (by decide +kernel)
private theorem interval616512 : Range fixed 616512 128 := verified_hot (by decide +kernel)
private theorem interval616640 : Range fixed 616640 128 := verified_hot (by decide +kernel)

theorem page599 : Range fixed 615744 1024 :=
  (((interval615744.append interval615872).append (interval616000.append interval616128)).append ((interval616256.append interval616384).append (interval616512.append interval616640)))

end Sic4.Anchor.Replay.GraphTrace
