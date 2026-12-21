import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 525633 through 526656. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval525632 : Range fixed 525632 128 := verified_hot (by decide +kernel)
private theorem interval525760 : Range fixed 525760 128 := verified_hot (by decide +kernel)
private theorem interval525888 : Range fixed 525888 128 := verified_hot (by decide +kernel)
private theorem interval526016 : Range fixed 526016 128 := verified_hot (by decide +kernel)
private theorem interval526144 : Range fixed 526144 128 := verified_hot (by decide +kernel)
private theorem interval526272 : Range fixed 526272 128 := verified_hot (by decide +kernel)
private theorem interval526400 : Range fixed 526400 128 := verified_hot (by decide +kernel)
private theorem interval526528 : Range fixed 526528 128 := verified_hot (by decide +kernel)

theorem page511 : Range fixed 525632 1024 :=
  (((interval525632.append interval525760).append (interval525888.append interval526016)).append ((interval526144.append interval526272).append (interval526400.append interval526528)))

end Sic4.Anchor.Replay.GraphTrace
