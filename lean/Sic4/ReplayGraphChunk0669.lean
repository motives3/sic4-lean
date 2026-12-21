import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 687425 through 688448. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval687424 : Range fixed 687424 128 := verified_hot (by decide +kernel)
private theorem interval687552 : Range fixed 687552 128 := verified_hot (by decide +kernel)
private theorem interval687680 : Range fixed 687680 128 := verified_hot (by decide +kernel)
private theorem interval687808 : Range fixed 687808 128 := verified_hot (by decide +kernel)
private theorem interval687936 : Range fixed 687936 128 := verified_hot (by decide +kernel)
private theorem interval688064 : Range fixed 688064 128 := verified_hot (by decide +kernel)
private theorem interval688192 : Range fixed 688192 128 := verified_hot (by decide +kernel)
private theorem interval688320 : Range fixed 688320 128 := verified_hot (by decide +kernel)

theorem page669 : Range fixed 687424 1024 :=
  (((interval687424.append interval687552).append (interval687680.append interval687808)).append ((interval687936.append interval688064).append (interval688192.append interval688320)))

end Sic4.Anchor.Replay.GraphTrace
