import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 610625 through 611648. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval610624 : Range fixed 610624 128 := verified_hot (by decide +kernel)
private theorem interval610752 : Range fixed 610752 128 := verified_hot (by decide +kernel)
private theorem interval610880 : Range fixed 610880 128 := verified_hot (by decide +kernel)
private theorem interval611008 : Range fixed 611008 128 := verified_hot (by decide +kernel)
private theorem interval611136 : Range fixed 611136 128 := verified_hot (by decide +kernel)
private theorem interval611264 : Range fixed 611264 128 := verified_hot (by decide +kernel)
private theorem interval611392 : Range fixed 611392 128 := verified_hot (by decide +kernel)
private theorem interval611520 : Range fixed 611520 128 := verified_hot (by decide +kernel)

theorem page594 : Range fixed 610624 1024 :=
  (((interval610624.append interval610752).append (interval610880.append interval611008)).append ((interval611136.append interval611264).append (interval611392.append interval611520)))

end Sic4.Anchor.Replay.GraphTrace
