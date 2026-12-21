import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 734529 through 735552. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval734528 : Range fixed 734528 128 := verified_hot (by decide +kernel)
private theorem interval734656 : Range fixed 734656 128 := verified_hot (by decide +kernel)
private theorem interval734784 : Range fixed 734784 128 := verified_hot (by decide +kernel)
private theorem interval734912 : Range fixed 734912 128 := verified_hot (by decide +kernel)
private theorem interval735040 : Range fixed 735040 128 := verified_hot (by decide +kernel)
private theorem interval735168 : Range fixed 735168 128 := verified_hot (by decide +kernel)
private theorem interval735296 : Range fixed 735296 128 := verified_hot (by decide +kernel)
private theorem interval735424 : Range fixed 735424 128 := verified_hot (by decide +kernel)

theorem page715 : Range fixed 734528 1024 :=
  (((interval734528.append interval734656).append (interval734784.append interval734912)).append ((interval735040.append interval735168).append (interval735296.append interval735424)))

end Sic4.Anchor.Replay.GraphTrace
