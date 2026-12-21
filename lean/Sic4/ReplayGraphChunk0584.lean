import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 600385 through 601408. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval600384 : Range fixed 600384 128 := verified_hot (by decide +kernel)
private theorem interval600512 : Range fixed 600512 128 := verified_hot (by decide +kernel)
private theorem interval600640 : Range fixed 600640 128 := verified_hot (by decide +kernel)
private theorem interval600768 : Range fixed 600768 128 := verified_hot (by decide +kernel)
private theorem interval600896 : Range fixed 600896 128 := verified_hot (by decide +kernel)
private theorem interval601024 : Range fixed 601024 128 := verified_hot (by decide +kernel)
private theorem interval601152 : Range fixed 601152 128 := verified_hot (by decide +kernel)
private theorem interval601280 : Range fixed 601280 128 := verified_hot (by decide +kernel)

theorem page584 : Range fixed 600384 1024 :=
  (((interval600384.append interval600512).append (interval600640.append interval600768)).append ((interval600896.append interval601024).append (interval601152.append interval601280)))

end Sic4.Anchor.Replay.GraphTrace
