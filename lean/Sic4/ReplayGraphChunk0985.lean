import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1011009 through 1012032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1011008 : Range fixed 1011008 128 := verified_hot (by decide +kernel)
private theorem interval1011136 : Range fixed 1011136 128 := verified_hot (by decide +kernel)
private theorem interval1011264 : Range fixed 1011264 128 := verified_hot (by decide +kernel)
private theorem interval1011392 : Range fixed 1011392 128 := verified_hot (by decide +kernel)
private theorem interval1011520 : Range fixed 1011520 128 := verified_hot (by decide +kernel)
private theorem interval1011648 : Range fixed 1011648 128 := verified_hot (by decide +kernel)
private theorem interval1011776 : Range fixed 1011776 128 := verified_hot (by decide +kernel)
private theorem interval1011904 : Range fixed 1011904 128 := verified_hot (by decide +kernel)

theorem page985 : Range fixed 1011008 1024 :=
  (((interval1011008.append interval1011136).append (interval1011264.append interval1011392)).append ((interval1011520.append interval1011648).append (interval1011776.append interval1011904)))

end Sic4.Anchor.Replay.GraphTrace
