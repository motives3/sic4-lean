import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 999745 through 1000768. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval999744 : Range fixed 999744 128 := verified_hot (by decide +kernel)
private theorem interval999872 : Range fixed 999872 128 := verified_hot (by decide +kernel)
private theorem interval1000000 : Range fixed 1000000 128 := verified_hot (by decide +kernel)
private theorem interval1000128 : Range fixed 1000128 128 := verified_hot (by decide +kernel)
private theorem interval1000256 : Range fixed 1000256 128 := verified_hot (by decide +kernel)
private theorem interval1000384 : Range fixed 1000384 128 := verified_hot (by decide +kernel)
private theorem interval1000512 : Range fixed 1000512 128 := verified_hot (by decide +kernel)
private theorem interval1000640 : Range fixed 1000640 128 := verified_hot (by decide +kernel)

theorem page974 : Range fixed 999744 1024 :=
  (((interval999744.append interval999872).append (interval1000000.append interval1000128)).append ((interval1000256.append interval1000384).append (interval1000512.append interval1000640)))

end Sic4.Anchor.Replay.GraphTrace
