import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 548161 through 549184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval548160 : Range fixed 548160 128 := verified_hot (by decide +kernel)
private theorem interval548288 : Range fixed 548288 128 := verified_hot (by decide +kernel)
private theorem interval548416 : Range fixed 548416 128 := verified_hot (by decide +kernel)
private theorem interval548544 : Range fixed 548544 128 := verified_hot (by decide +kernel)
private theorem interval548672 : Range fixed 548672 128 := verified_hot (by decide +kernel)
private theorem interval548800 : Range fixed 548800 128 := verified_hot (by decide +kernel)
private theorem interval548928 : Range fixed 548928 128 := verified_hot (by decide +kernel)
private theorem interval549056 : Range fixed 549056 128 := verified_hot (by decide +kernel)

theorem page533 : Range fixed 548160 1024 :=
  (((interval548160.append interval548288).append (interval548416.append interval548544)).append ((interval548672.append interval548800).append (interval548928.append interval549056)))

end Sic4.Anchor.Replay.GraphTrace
