import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 102721 through 103744. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval102720 : Range fixed 102720 128 := verified_hot (by decide +kernel)
private theorem interval102848 : Range fixed 102848 128 := verified_hot (by decide +kernel)
private theorem interval102976 : Range fixed 102976 128 := verified_hot (by decide +kernel)
private theorem interval103104 : Range fixed 103104 128 := verified_hot (by decide +kernel)
private theorem interval103232 : Range fixed 103232 128 := verified_hot (by decide +kernel)
private theorem interval103360 : Range fixed 103360 128 := verified_hot (by decide +kernel)
private theorem interval103488 : Range fixed 103488 128 := verified_hot (by decide +kernel)
private theorem interval103616 : Range fixed 103616 128 := verified_hot (by decide +kernel)

theorem page98 : Range fixed 102720 1024 :=
  (((interval102720.append interval102848).append (interval102976.append interval103104)).append ((interval103232.append interval103360).append (interval103488.append interval103616)))

end Sic4.Anchor.Replay.GraphTrace
