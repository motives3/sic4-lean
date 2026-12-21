import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 350529 through 351552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval350528 : Range fixed 350528 128 := verified_hot (by decide +kernel)
private theorem interval350656 : Range fixed 350656 128 := verified_hot (by decide +kernel)
private theorem interval350784 : Range fixed 350784 128 := verified_hot (by decide +kernel)
private theorem interval350912 : Range fixed 350912 128 := verified_hot (by decide +kernel)
private theorem interval351040 : Range fixed 351040 128 := verified_hot (by decide +kernel)
private theorem interval351168 : Range fixed 351168 128 := verified_hot (by decide +kernel)
private theorem interval351296 : Range fixed 351296 128 := verified_hot (by decide +kernel)
private theorem interval351424 : Range fixed 351424 128 := verified_hot (by decide +kernel)

theorem page340 : Range fixed 350528 1024 :=
  (((interval350528.append interval350656).append (interval350784.append interval350912)).append ((interval351040.append interval351168).append (interval351296.append interval351424)))

end Sic4.Anchor.Replay.GraphTrace
