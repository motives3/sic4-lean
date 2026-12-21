import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 245057 through 246080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval245056 : Range fixed 245056 128 := verified_hot (by decide +kernel)
private theorem interval245184 : Range fixed 245184 128 := verified_hot (by decide +kernel)
private theorem interval245312 : Range fixed 245312 128 := verified_hot (by decide +kernel)
private theorem interval245440 : Range fixed 245440 128 := verified_hot (by decide +kernel)
private theorem interval245568 : Range fixed 245568 128 := verified_hot (by decide +kernel)
private theorem interval245696 : Range fixed 245696 128 := verified_hot (by decide +kernel)
private theorem interval245824 : Range fixed 245824 128 := verified_hot (by decide +kernel)
private theorem interval245952 : Range fixed 245952 128 := verified_hot (by decide +kernel)

theorem page237 : Range fixed 245056 1024 :=
  (((interval245056.append interval245184).append (interval245312.append interval245440)).append ((interval245568.append interval245696).append (interval245824.append interval245952)))

end Sic4.Anchor.Replay.GraphTrace
