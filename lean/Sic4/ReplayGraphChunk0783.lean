import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 804161 through 805184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval804160 : Range fixed 804160 128 := verified_hot (by decide +kernel)
private theorem interval804288 : Range fixed 804288 128 := verified_hot (by decide +kernel)
private theorem interval804416 : Range fixed 804416 128 := verified_hot (by decide +kernel)
private theorem interval804544 : Range fixed 804544 128 := verified_hot (by decide +kernel)
private theorem interval804672 : Range fixed 804672 128 := verified_hot (by decide +kernel)
private theorem interval804800 : Range fixed 804800 128 := verified_hot (by decide +kernel)
private theorem interval804928 : Range fixed 804928 128 := verified_hot (by decide +kernel)
private theorem interval805056 : Range fixed 805056 128 := verified_hot (by decide +kernel)

theorem page783 : Range fixed 804160 1024 :=
  (((interval804160.append interval804288).append (interval804416.append interval804544)).append ((interval804672.append interval804800).append (interval804928.append interval805056)))

end Sic4.Anchor.Replay.GraphTrace
