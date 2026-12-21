import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 389441 through 390464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval389440 : Range fixed 389440 128 := verified_hot (by decide +kernel)
private theorem interval389568 : Range fixed 389568 128 := verified_hot (by decide +kernel)
private theorem interval389696 : Range fixed 389696 128 := verified_hot (by decide +kernel)
private theorem interval389824 : Range fixed 389824 128 := verified_hot (by decide +kernel)
private theorem interval389952 : Range fixed 389952 128 := verified_hot (by decide +kernel)
private theorem interval390080 : Range fixed 390080 128 := verified_hot (by decide +kernel)
private theorem interval390208 : Range fixed 390208 128 := verified_hot (by decide +kernel)
private theorem interval390336 : Range fixed 390336 128 := verified_hot (by decide +kernel)

theorem page378 : Range fixed 389440 1024 :=
  (((interval389440.append interval389568).append (interval389696.append interval389824)).append ((interval389952.append interval390080).append (interval390208.append interval390336)))

end Sic4.Anchor.Replay.GraphTrace
