import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 292161 through 293184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval292160 : Range fixed 292160 128 := verified_hot (by decide +kernel)
private theorem interval292288 : Range fixed 292288 128 := verified_hot (by decide +kernel)
private theorem interval292416 : Range fixed 292416 128 := verified_hot (by decide +kernel)
private theorem interval292544 : Range fixed 292544 128 := verified_hot (by decide +kernel)
private theorem interval292672 : Range fixed 292672 128 := verified_hot (by decide +kernel)
private theorem interval292800 : Range fixed 292800 128 := verified_hot (by decide +kernel)
private theorem interval292928 : Range fixed 292928 128 := verified_hot (by decide +kernel)
private theorem interval293056 : Range fixed 293056 128 := verified_hot (by decide +kernel)

theorem page283 : Range fixed 292160 1024 :=
  (((interval292160.append interval292288).append (interval292416.append interval292544)).append ((interval292672.append interval292800).append (interval292928.append interval293056)))

end Sic4.Anchor.Replay.GraphTrace
