import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 100673 through 101696. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval100672 : Range fixed 100672 128 := verified_hot (by decide +kernel)
private theorem interval100800 : Range fixed 100800 128 := verified_hot (by decide +kernel)
private theorem interval100928 : Range fixed 100928 128 := verified_hot (by decide +kernel)
private theorem interval101056 : Range fixed 101056 128 := verified_hot (by decide +kernel)
private theorem interval101184 : Range fixed 101184 128 := verified_hot (by decide +kernel)
private theorem interval101312 : Range fixed 101312 128 := verified_hot (by decide +kernel)
private theorem interval101440 : Range fixed 101440 128 := verified_hot (by decide +kernel)
private theorem interval101568 : Range fixed 101568 128 := verified_hot (by decide +kernel)

theorem page96 : Range fixed 100672 1024 :=
  (((interval100672.append interval100800).append (interval100928.append interval101056)).append ((interval101184.append interval101312).append (interval101440.append interval101568)))

end Sic4.Anchor.Replay.GraphTrace
