import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 33089 through 34112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval33088 : Range fixed 33088 128 := verified_hot (by decide +kernel)
private theorem interval33216 : Range fixed 33216 128 := verified_hot (by decide +kernel)
private theorem interval33344 : Range fixed 33344 128 := verified_hot (by decide +kernel)
private theorem interval33472 : Range fixed 33472 128 := verified_hot (by decide +kernel)
private theorem interval33600 : Range fixed 33600 128 := verified_hot (by decide +kernel)
private theorem interval33728 : Range fixed 33728 128 := verified_hot (by decide +kernel)
private theorem interval33856 : Range fixed 33856 128 := verified_hot (by decide +kernel)
private theorem interval33984 : Range fixed 33984 128 := verified_hot (by decide +kernel)

theorem page30 : Range fixed 33088 1024 :=
  (((interval33088.append interval33216).append (interval33344.append interval33472)).append ((interval33600.append interval33728).append (interval33856.append interval33984)))

end Sic4.Anchor.Replay.GraphTrace
