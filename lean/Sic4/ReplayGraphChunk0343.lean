import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 353601 through 354624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval353600 : Range fixed 353600 128 := verified_hot (by decide +kernel)
private theorem interval353728 : Range fixed 353728 128 := verified_hot (by decide +kernel)
private theorem interval353856 : Range fixed 353856 128 := verified_hot (by decide +kernel)
private theorem interval353984 : Range fixed 353984 128 := verified_hot (by decide +kernel)
private theorem interval354112 : Range fixed 354112 128 := verified_hot (by decide +kernel)
private theorem interval354240 : Range fixed 354240 128 := verified_hot (by decide +kernel)
private theorem interval354368 : Range fixed 354368 128 := verified_hot (by decide +kernel)
private theorem interval354496 : Range fixed 354496 128 := verified_hot (by decide +kernel)

theorem page343 : Range fixed 353600 1024 :=
  (((interval353600.append interval353728).append (interval353856.append interval353984)).append ((interval354112.append interval354240).append (interval354368.append interval354496)))

end Sic4.Anchor.Replay.GraphTrace
