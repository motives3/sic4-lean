import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 561473 through 562496. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval561472 : Range fixed 561472 128 := verified_hot (by decide +kernel)
private theorem interval561600 : Range fixed 561600 128 := verified_hot (by decide +kernel)
private theorem interval561728 : Range fixed 561728 128 := verified_hot (by decide +kernel)
private theorem interval561856 : Range fixed 561856 128 := verified_hot (by decide +kernel)
private theorem interval561984 : Range fixed 561984 128 := verified_hot (by decide +kernel)
private theorem interval562112 : Range fixed 562112 128 := verified_hot (by decide +kernel)
private theorem interval562240 : Range fixed 562240 128 := verified_hot (by decide +kernel)
private theorem interval562368 : Range fixed 562368 128 := verified_hot (by decide +kernel)

theorem page546 : Range fixed 561472 1024 :=
  (((interval561472.append interval561600).append (interval561728.append interval561856)).append ((interval561984.append interval562112).append (interval562240.append interval562368)))

end Sic4.Anchor.Replay.GraphTrace
