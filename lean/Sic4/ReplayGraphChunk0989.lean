import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1015105 through 1016128. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1015104 : Range fixed 1015104 128 := verified_hot (by decide +kernel)
private theorem interval1015232 : Range fixed 1015232 128 := verified_hot (by decide +kernel)
private theorem interval1015360 : Range fixed 1015360 128 := verified_hot (by decide +kernel)
private theorem interval1015488 : Range fixed 1015488 128 := verified_hot (by decide +kernel)
private theorem interval1015616 : Range fixed 1015616 128 := verified_hot (by decide +kernel)
private theorem interval1015744 : Range fixed 1015744 128 := verified_hot (by decide +kernel)
private theorem interval1015872 : Range fixed 1015872 128 := verified_hot (by decide +kernel)
private theorem interval1016000 : Range fixed 1016000 128 := verified_hot (by decide +kernel)

theorem page989 : Range fixed 1015104 1024 :=
  (((interval1015104.append interval1015232).append (interval1015360.append interval1015488)).append ((interval1015616.append interval1015744).append (interval1015872.append interval1016000)))

end Sic4.Anchor.Replay.GraphTrace
