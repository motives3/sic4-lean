import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 171329 through 172352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval171328 : Range fixed 171328 128 := verified_hot (by decide +kernel)
private theorem interval171456 : Range fixed 171456 128 := verified_hot (by decide +kernel)
private theorem interval171584 : Range fixed 171584 128 := verified_hot (by decide +kernel)
private theorem interval171712 : Range fixed 171712 128 := verified_hot (by decide +kernel)
private theorem interval171840 : Range fixed 171840 128 := verified_hot (by decide +kernel)
private theorem interval171968 : Range fixed 171968 128 := verified_hot (by decide +kernel)
private theorem interval172096 : Range fixed 172096 128 := verified_hot (by decide +kernel)
private theorem interval172224 : Range fixed 172224 128 := verified_hot (by decide +kernel)

theorem page165 : Range fixed 171328 1024 :=
  (((interval171328.append interval171456).append (interval171584.append interval171712)).append ((interval171840.append interval171968).append (interval172096.append interval172224)))

end Sic4.Anchor.Replay.GraphTrace
