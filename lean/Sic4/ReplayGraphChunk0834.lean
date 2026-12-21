import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 856385 through 857408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval856384 : Range fixed 856384 128 := verified_hot (by decide +kernel)
private theorem interval856512 : Range fixed 856512 128 := verified_hot (by decide +kernel)
private theorem interval856640 : Range fixed 856640 128 := verified_hot (by decide +kernel)
private theorem interval856768 : Range fixed 856768 128 := verified_hot (by decide +kernel)
private theorem interval856896 : Range fixed 856896 128 := verified_hot (by decide +kernel)
private theorem interval857024 : Range fixed 857024 128 := verified_hot (by decide +kernel)
private theorem interval857152 : Range fixed 857152 128 := verified_hot (by decide +kernel)
private theorem interval857280 : Range fixed 857280 128 := verified_hot (by decide +kernel)

theorem page834 : Range fixed 856384 1024 :=
  (((interval856384.append interval856512).append (interval856640.append interval856768)).append ((interval856896.append interval857024).append (interval857152.append interval857280)))

end Sic4.Anchor.Replay.GraphTrace
