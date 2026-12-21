import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 604481 through 605504. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval604480 : Range fixed 604480 128 := verified_hot (by decide +kernel)
private theorem interval604608 : Range fixed 604608 128 := verified_hot (by decide +kernel)
private theorem interval604736 : Range fixed 604736 128 := verified_hot (by decide +kernel)
private theorem interval604864 : Range fixed 604864 128 := verified_hot (by decide +kernel)
private theorem interval604992 : Range fixed 604992 128 := verified_hot (by decide +kernel)
private theorem interval605120 : Range fixed 605120 128 := verified_hot (by decide +kernel)
private theorem interval605248 : Range fixed 605248 128 := verified_hot (by decide +kernel)
private theorem interval605376 : Range fixed 605376 128 := verified_hot (by decide +kernel)

theorem page588 : Range fixed 604480 1024 :=
  (((interval604480.append interval604608).append (interval604736.append interval604864)).append ((interval604992.append interval605120).append (interval605248.append interval605376)))

end Sic4.Anchor.Replay.GraphTrace
