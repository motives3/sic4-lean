import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 501057 through 502080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval501056 : Range fixed 501056 128 := verified_hot (by decide +kernel)
private theorem interval501184 : Range fixed 501184 128 := verified_hot (by decide +kernel)
private theorem interval501312 : Range fixed 501312 128 := verified_hot (by decide +kernel)
private theorem interval501440 : Range fixed 501440 128 := verified_hot (by decide +kernel)
private theorem interval501568 : Range fixed 501568 128 := verified_hot (by decide +kernel)
private theorem interval501696 : Range fixed 501696 128 := verified_hot (by decide +kernel)
private theorem interval501824 : Range fixed 501824 128 := verified_hot (by decide +kernel)
private theorem interval501952 : Range fixed 501952 128 := verified_hot (by decide +kernel)

theorem page487 : Range fixed 501056 1024 :=
  (((interval501056.append interval501184).append (interval501312.append interval501440)).append ((interval501568.append interval501696).append (interval501824.append interval501952)))

end Sic4.Anchor.Replay.GraphTrace
