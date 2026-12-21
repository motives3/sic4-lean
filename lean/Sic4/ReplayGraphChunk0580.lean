import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 596289 through 597312. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval596288 : Range fixed 596288 128 := verified_hot (by decide +kernel)
private theorem interval596416 : Range fixed 596416 128 := verified_hot (by decide +kernel)
private theorem interval596544 : Range fixed 596544 128 := verified_hot (by decide +kernel)
private theorem interval596672 : Range fixed 596672 128 := verified_hot (by decide +kernel)
private theorem interval596800 : Range fixed 596800 128 := verified_hot (by decide +kernel)
private theorem interval596928 : Range fixed 596928 128 := verified_hot (by decide +kernel)
private theorem interval597056 : Range fixed 597056 128 := verified_hot (by decide +kernel)
private theorem interval597184 : Range fixed 597184 128 := verified_hot (by decide +kernel)

theorem page580 : Range fixed 596288 1024 :=
  (((interval596288.append interval596416).append (interval596544.append interval596672)).append ((interval596800.append interval596928).append (interval597056.append interval597184)))

end Sic4.Anchor.Replay.GraphTrace
