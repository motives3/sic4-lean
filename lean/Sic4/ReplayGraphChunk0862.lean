import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 885057 through 886080. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval885056 : Range fixed 885056 128 := verified_hot (by decide +kernel)
private theorem interval885184 : Range fixed 885184 128 := verified_hot (by decide +kernel)
private theorem interval885312 : Range fixed 885312 128 := verified_hot (by decide +kernel)
private theorem interval885440 : Range fixed 885440 128 := verified_hot (by decide +kernel)
private theorem interval885568 : Range fixed 885568 128 := verified_hot (by decide +kernel)
private theorem interval885696 : Range fixed 885696 128 := verified_hot (by decide +kernel)
private theorem interval885824 : Range fixed 885824 128 := verified_hot (by decide +kernel)
private theorem interval885952 : Range fixed 885952 128 := verified_hot (by decide +kernel)

theorem page862 : Range fixed 885056 1024 :=
  (((interval885056.append interval885184).append (interval885312.append interval885440)).append ((interval885568.append interval885696).append (interval885824.append interval885952)))

end Sic4.Anchor.Replay.GraphTrace
