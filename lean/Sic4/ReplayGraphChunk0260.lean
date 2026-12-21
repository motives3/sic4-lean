import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 268609 through 269632. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval268608 : Range fixed 268608 128 := verified_hot (by decide +kernel)
private theorem interval268736 : Range fixed 268736 128 := verified_hot (by decide +kernel)
private theorem interval268864 : Range fixed 268864 128 := verified_hot (by decide +kernel)
private theorem interval268992 : Range fixed 268992 128 := verified_hot (by decide +kernel)
private theorem interval269120 : Range fixed 269120 128 := verified_hot (by decide +kernel)
private theorem interval269248 : Range fixed 269248 128 := verified_hot (by decide +kernel)
private theorem interval269376 : Range fixed 269376 128 := verified_hot (by decide +kernel)
private theorem interval269504 : Range fixed 269504 128 := verified_hot (by decide +kernel)

theorem page260 : Range fixed 268608 1024 :=
  (((interval268608.append interval268736).append (interval268864.append interval268992)).append ((interval269120.append interval269248).append (interval269376.append interval269504)))

end Sic4.Anchor.Replay.GraphTrace
