import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 467265 through 468288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval467264 : Range fixed 467264 128 := verified_hot (by decide +kernel)
private theorem interval467392 : Range fixed 467392 128 := verified_hot (by decide +kernel)
private theorem interval467520 : Range fixed 467520 128 := verified_hot (by decide +kernel)
private theorem interval467648 : Range fixed 467648 128 := verified_hot (by decide +kernel)
private theorem interval467776 : Range fixed 467776 128 := verified_hot (by decide +kernel)
private theorem interval467904 : Range fixed 467904 128 := verified_hot (by decide +kernel)
private theorem interval468032 : Range fixed 468032 128 := verified_hot (by decide +kernel)
private theorem interval468160 : Range fixed 468160 128 := verified_hot (by decide +kernel)

theorem page454 : Range fixed 467264 1024 :=
  (((interval467264.append interval467392).append (interval467520.append interval467648)).append ((interval467776.append interval467904).append (interval468032.append interval468160)))

end Sic4.Anchor.Replay.GraphTrace
