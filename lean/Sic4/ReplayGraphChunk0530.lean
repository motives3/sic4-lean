import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 545089 through 546112. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval545088 : Range fixed 545088 128 := verified_hot (by decide +kernel)
private theorem interval545216 : Range fixed 545216 128 := verified_hot (by decide +kernel)
private theorem interval545344 : Range fixed 545344 128 := verified_hot (by decide +kernel)
private theorem interval545472 : Range fixed 545472 128 := verified_hot (by decide +kernel)
private theorem interval545600 : Range fixed 545600 128 := verified_hot (by decide +kernel)
private theorem interval545728 : Range fixed 545728 128 := verified_hot (by decide +kernel)
private theorem interval545856 : Range fixed 545856 128 := verified_hot (by decide +kernel)
private theorem interval545984 : Range fixed 545984 128 := verified_hot (by decide +kernel)

theorem page530 : Range fixed 545088 1024 :=
  (((interval545088.append interval545216).append (interval545344.append interval545472)).append ((interval545600.append interval545728).append (interval545856.append interval545984)))

end Sic4.Anchor.Replay.GraphTrace
