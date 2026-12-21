import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 261441 through 262464. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval261440 : Range fixed 261440 128 := verified_hot (by decide +kernel)
private theorem interval261568 : Range fixed 261568 128 := verified_hot (by decide +kernel)
private theorem interval261696 : Range fixed 261696 128 := verified_hot (by decide +kernel)
private theorem interval261824 : Range fixed 261824 128 := verified_hot (by decide +kernel)
private theorem interval261952 : Range fixed 261952 128 := verified_hot (by decide +kernel)
private theorem interval262080 : Range fixed 262080 128 := verified_hot (by decide +kernel)
private theorem interval262208 : Range fixed 262208 128 := verified_hot (by decide +kernel)
private theorem interval262336 : Range fixed 262336 128 := verified_hot (by decide +kernel)

theorem page253 : Range fixed 261440 1024 :=
  (((interval261440.append interval261568).append (interval261696.append interval261824)).append ((interval261952.append interval262080).append (interval262208.append interval262336)))

end Sic4.Anchor.Replay.GraphTrace
