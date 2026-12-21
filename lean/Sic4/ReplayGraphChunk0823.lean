import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 845121 through 846144. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval845120 : Range fixed 845120 128 := verified_hot (by decide +kernel)
private theorem interval845248 : Range fixed 845248 128 := verified_hot (by decide +kernel)
private theorem interval845376 : Range fixed 845376 128 := verified_hot (by decide +kernel)
private theorem interval845504 : Range fixed 845504 128 := verified_hot (by decide +kernel)
private theorem interval845632 : Range fixed 845632 128 := verified_hot (by decide +kernel)
private theorem interval845760 : Range fixed 845760 128 := verified_hot (by decide +kernel)
private theorem interval845888 : Range fixed 845888 128 := verified_hot (by decide +kernel)
private theorem interval846016 : Range fixed 846016 128 := verified_hot (by decide +kernel)

theorem page823 : Range fixed 845120 1024 :=
  (((interval845120.append interval845248).append (interval845376.append interval845504)).append ((interval845632.append interval845760).append (interval845888.append interval846016)))

end Sic4.Anchor.Replay.GraphTrace
