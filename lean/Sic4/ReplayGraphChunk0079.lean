import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 83265 through 84288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval83264 : Range fixed 83264 128 := verified_hot (by decide +kernel)
private theorem interval83392 : Range fixed 83392 128 := verified_hot (by decide +kernel)
private theorem interval83520 : Range fixed 83520 128 := verified_hot (by decide +kernel)
private theorem interval83648 : Range fixed 83648 128 := verified_hot (by decide +kernel)
private theorem interval83776 : Range fixed 83776 128 := verified_hot (by decide +kernel)
private theorem interval83904 : Range fixed 83904 128 := verified_hot (by decide +kernel)
private theorem interval84032 : Range fixed 84032 128 := verified_hot (by decide +kernel)
private theorem interval84160 : Range fixed 84160 128 := verified_hot (by decide +kernel)

theorem page79 : Range fixed 83264 1024 :=
  (((interval83264.append interval83392).append (interval83520.append interval83648)).append ((interval83776.append interval83904).append (interval84032.append interval84160)))

end Sic4.Anchor.Replay.GraphTrace
