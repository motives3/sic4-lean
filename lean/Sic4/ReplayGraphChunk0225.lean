import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 232769 through 233792. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval232768 : Range fixed 232768 128 := verified_hot (by decide +kernel)
private theorem interval232896 : Range fixed 232896 128 := verified_hot (by decide +kernel)
private theorem interval233024 : Range fixed 233024 128 := verified_hot (by decide +kernel)
private theorem interval233152 : Range fixed 233152 128 := verified_hot (by decide +kernel)
private theorem interval233280 : Range fixed 233280 128 := verified_hot (by decide +kernel)
private theorem interval233408 : Range fixed 233408 128 := verified_hot (by decide +kernel)
private theorem interval233536 : Range fixed 233536 128 := verified_hot (by decide +kernel)
private theorem interval233664 : Range fixed 233664 128 := verified_hot (by decide +kernel)

theorem page225 : Range fixed 232768 1024 :=
  (((interval232768.append interval232896).append (interval233024.append interval233152)).append ((interval233280.append interval233408).append (interval233536.append interval233664)))

end Sic4.Anchor.Replay.GraphTrace
