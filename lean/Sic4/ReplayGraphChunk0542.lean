import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 557377 through 558400. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval557376 : Range fixed 557376 128 := verified_hot (by decide +kernel)
private theorem interval557504 : Range fixed 557504 128 := verified_hot (by decide +kernel)
private theorem interval557632 : Range fixed 557632 128 := verified_hot (by decide +kernel)
private theorem interval557760 : Range fixed 557760 128 := verified_hot (by decide +kernel)
private theorem interval557888 : Range fixed 557888 128 := verified_hot (by decide +kernel)
private theorem interval558016 : Range fixed 558016 128 := verified_hot (by decide +kernel)
private theorem interval558144 : Range fixed 558144 128 := verified_hot (by decide +kernel)
private theorem interval558272 : Range fixed 558272 128 := verified_hot (by decide +kernel)

theorem page542 : Range fixed 557376 1024 :=
  (((interval557376.append interval557504).append (interval557632.append interval557760)).append ((interval557888.append interval558016).append (interval558144.append interval558272)))

end Sic4.Anchor.Replay.GraphTrace
