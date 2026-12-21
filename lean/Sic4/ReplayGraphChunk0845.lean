import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 867649 through 868672. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval867648 : Range fixed 867648 128 := verified_hot (by decide +kernel)
private theorem interval867776 : Range fixed 867776 128 := verified_hot (by decide +kernel)
private theorem interval867904 : Range fixed 867904 128 := verified_hot (by decide +kernel)
private theorem interval868032 : Range fixed 868032 128 := verified_hot (by decide +kernel)
private theorem interval868160 : Range fixed 868160 128 := verified_hot (by decide +kernel)
private theorem interval868288 : Range fixed 868288 128 := verified_hot (by decide +kernel)
private theorem interval868416 : Range fixed 868416 128 := verified_hot (by decide +kernel)
private theorem interval868544 : Range fixed 868544 128 := verified_hot (by decide +kernel)

theorem page845 : Range fixed 867648 1024 :=
  (((interval867648.append interval867776).append (interval867904.append interval868032)).append ((interval868160.append interval868288).append (interval868416.append interval868544)))

end Sic4.Anchor.Replay.GraphTrace
