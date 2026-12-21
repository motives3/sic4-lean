import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 325953 through 326976. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval325952 : Range fixed 325952 128 := verified_hot (by decide +kernel)
private theorem interval326080 : Range fixed 326080 128 := verified_hot (by decide +kernel)
private theorem interval326208 : Range fixed 326208 128 := verified_hot (by decide +kernel)
private theorem interval326336 : Range fixed 326336 128 := verified_hot (by decide +kernel)
private theorem interval326464 : Range fixed 326464 128 := verified_hot (by decide +kernel)
private theorem interval326592 : Range fixed 326592 128 := verified_hot (by decide +kernel)
private theorem interval326720 : Range fixed 326720 128 := verified_hot (by decide +kernel)
private theorem interval326848 : Range fixed 326848 128 := verified_hot (by decide +kernel)

theorem page316 : Range fixed 325952 1024 :=
  (((interval325952.append interval326080).append (interval326208.append interval326336)).append ((interval326464.append interval326592).append (interval326720.append interval326848)))

end Sic4.Anchor.Replay.GraphTrace
