import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 803137 through 804160. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval803136 : Range fixed 803136 128 := verified_hot (by decide +kernel)
private theorem interval803264 : Range fixed 803264 128 := verified_hot (by decide +kernel)
private theorem interval803392 : Range fixed 803392 128 := verified_hot (by decide +kernel)
private theorem interval803520 : Range fixed 803520 128 := verified_hot (by decide +kernel)
private theorem interval803648 : Range fixed 803648 128 := verified_hot (by decide +kernel)
private theorem interval803776 : Range fixed 803776 128 := verified_hot (by decide +kernel)
private theorem interval803904 : Range fixed 803904 128 := verified_hot (by decide +kernel)
private theorem interval804032 : Range fixed 804032 128 := verified_hot (by decide +kernel)

theorem page782 : Range fixed 803136 1024 :=
  (((interval803136.append interval803264).append (interval803392.append interval803520)).append ((interval803648.append interval803776).append (interval803904.append interval804032)))

end Sic4.Anchor.Replay.GraphTrace
