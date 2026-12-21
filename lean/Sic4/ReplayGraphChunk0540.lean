import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 555329 through 556352. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval555328 : Range fixed 555328 128 := verified_hot (by decide +kernel)
private theorem interval555456 : Range fixed 555456 128 := verified_hot (by decide +kernel)
private theorem interval555584 : Range fixed 555584 128 := verified_hot (by decide +kernel)
private theorem interval555712 : Range fixed 555712 128 := verified_hot (by decide +kernel)
private theorem interval555840 : Range fixed 555840 128 := verified_hot (by decide +kernel)
private theorem interval555968 : Range fixed 555968 128 := verified_hot (by decide +kernel)
private theorem interval556096 : Range fixed 556096 128 := verified_hot (by decide +kernel)
private theorem interval556224 : Range fixed 556224 128 := verified_hot (by decide +kernel)

theorem page540 : Range fixed 555328 1024 :=
  (((interval555328.append interval555456).append (interval555584.append interval555712)).append ((interval555840.append interval555968).append (interval556096.append interval556224)))

end Sic4.Anchor.Replay.GraphTrace
