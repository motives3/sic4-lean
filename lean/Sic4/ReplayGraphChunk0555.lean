import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 570689 through 571712. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval570688 : Range fixed 570688 128 := verified_hot (by decide +kernel)
private theorem interval570816 : Range fixed 570816 128 := verified_hot (by decide +kernel)
private theorem interval570944 : Range fixed 570944 128 := verified_hot (by decide +kernel)
private theorem interval571072 : Range fixed 571072 128 := verified_hot (by decide +kernel)
private theorem interval571200 : Range fixed 571200 128 := verified_hot (by decide +kernel)
private theorem interval571328 : Range fixed 571328 128 := verified_hot (by decide +kernel)
private theorem interval571456 : Range fixed 571456 128 := verified_hot (by decide +kernel)
private theorem interval571584 : Range fixed 571584 128 := verified_hot (by decide +kernel)

theorem page555 : Range fixed 570688 1024 :=
  (((interval570688.append interval570816).append (interval570944.append interval571072)).append ((interval571200.append interval571328).append (interval571456.append interval571584)))

end Sic4.Anchor.Replay.GraphTrace
