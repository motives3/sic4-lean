import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 644417 through 645440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval644416 : Range fixed 644416 128 := verified_hot (by decide +kernel)
private theorem interval644544 : Range fixed 644544 128 := verified_hot (by decide +kernel)
private theorem interval644672 : Range fixed 644672 128 := verified_hot (by decide +kernel)
private theorem interval644800 : Range fixed 644800 128 := verified_hot (by decide +kernel)
private theorem interval644928 : Range fixed 644928 128 := verified_hot (by decide +kernel)
private theorem interval645056 : Range fixed 645056 128 := verified_hot (by decide +kernel)
private theorem interval645184 : Range fixed 645184 128 := verified_hot (by decide +kernel)
private theorem interval645312 : Range fixed 645312 128 := verified_hot (by decide +kernel)

theorem page627 : Range fixed 644416 1024 :=
  (((interval644416.append interval644544).append (interval644672.append interval644800)).append ((interval644928.append interval645056).append (interval645184.append interval645312)))

end Sic4.Anchor.Replay.GraphTrace
