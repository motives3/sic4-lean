import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 308545 through 309568. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval308544 : Range fixed 308544 128 := verified_hot (by decide +kernel)
private theorem interval308672 : Range fixed 308672 128 := verified_hot (by decide +kernel)
private theorem interval308800 : Range fixed 308800 128 := verified_hot (by decide +kernel)
private theorem interval308928 : Range fixed 308928 128 := verified_hot (by decide +kernel)
private theorem interval309056 : Range fixed 309056 128 := verified_hot (by decide +kernel)
private theorem interval309184 : Range fixed 309184 128 := verified_hot (by decide +kernel)
private theorem interval309312 : Range fixed 309312 128 := verified_hot (by decide +kernel)
private theorem interval309440 : Range fixed 309440 128 := verified_hot (by decide +kernel)

theorem page299 : Range fixed 308544 1024 :=
  (((interval308544.append interval308672).append (interval308800.append interval308928)).append ((interval309056.append interval309184).append (interval309312.append interval309440)))

end Sic4.Anchor.Replay.GraphTrace
