import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 609601 through 610624. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval609600 : Range fixed 609600 128 := verified_hot (by decide +kernel)
private theorem interval609728 : Range fixed 609728 128 := verified_hot (by decide +kernel)
private theorem interval609856 : Range fixed 609856 128 := verified_hot (by decide +kernel)
private theorem interval609984 : Range fixed 609984 128 := verified_hot (by decide +kernel)
private theorem interval610112 : Range fixed 610112 128 := verified_hot (by decide +kernel)
private theorem interval610240 : Range fixed 610240 128 := verified_hot (by decide +kernel)
private theorem interval610368 : Range fixed 610368 128 := verified_hot (by decide +kernel)
private theorem interval610496 : Range fixed 610496 128 := verified_hot (by decide +kernel)

theorem page593 : Range fixed 609600 1024 :=
  (((interval609600.append interval609728).append (interval609856.append interval609984)).append ((interval610112.append interval610240).append (interval610368.append interval610496)))

end Sic4.Anchor.Replay.GraphTrace
