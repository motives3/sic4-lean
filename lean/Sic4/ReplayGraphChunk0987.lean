import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1013057 through 1014080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1013056 : Range fixed 1013056 128 := verified_hot (by decide +kernel)
private theorem interval1013184 : Range fixed 1013184 128 := verified_hot (by decide +kernel)
private theorem interval1013312 : Range fixed 1013312 128 := verified_hot (by decide +kernel)
private theorem interval1013440 : Range fixed 1013440 128 := verified_hot (by decide +kernel)
private theorem interval1013568 : Range fixed 1013568 128 := verified_hot (by decide +kernel)
private theorem interval1013696 : Range fixed 1013696 128 := verified_hot (by decide +kernel)
private theorem interval1013824 : Range fixed 1013824 128 := verified_hot (by decide +kernel)
private theorem interval1013952 : Range fixed 1013952 128 := verified_hot (by decide +kernel)

theorem page987 : Range fixed 1013056 1024 :=
  (((interval1013056.append interval1013184).append (interval1013312.append interval1013440)).append ((interval1013568.append interval1013696).append (interval1013824.append interval1013952)))

end Sic4.Anchor.Replay.GraphTrace
