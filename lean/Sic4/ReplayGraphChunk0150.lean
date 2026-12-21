import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 155969 through 156992. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval155968 : Range fixed 155968 128 := verified_hot (by decide +kernel)
private theorem interval156096 : Range fixed 156096 128 := verified_hot (by decide +kernel)
private theorem interval156224 : Range fixed 156224 128 := verified_hot (by decide +kernel)
private theorem interval156352 : Range fixed 156352 128 := verified_hot (by decide +kernel)
private theorem interval156480 : Range fixed 156480 128 := verified_hot (by decide +kernel)
private theorem interval156608 : Range fixed 156608 128 := verified_hot (by decide +kernel)
private theorem interval156736 : Range fixed 156736 128 := verified_hot (by decide +kernel)
private theorem interval156864 : Range fixed 156864 128 := verified_hot (by decide +kernel)

theorem page150 : Range fixed 155968 1024 :=
  (((interval155968.append interval156096).append (interval156224.append interval156352)).append ((interval156480.append interval156608).append (interval156736.append interval156864)))

end Sic4.Anchor.Replay.GraphTrace
