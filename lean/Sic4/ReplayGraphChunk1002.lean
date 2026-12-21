import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1028417 through 1029440. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1028416 : Range fixed 1028416 128 := verified_hot (by decide +kernel)
private theorem interval1028544 : Range fixed 1028544 128 := verified_hot (by decide +kernel)
private theorem interval1028672 : Range fixed 1028672 128 := verified_hot (by decide +kernel)
private theorem interval1028800 : Range fixed 1028800 128 := verified_hot (by decide +kernel)
private theorem interval1028928 : Range fixed 1028928 128 := verified_hot (by decide +kernel)
private theorem interval1029056 : Range fixed 1029056 128 := verified_hot (by decide +kernel)
private theorem interval1029184 : Range fixed 1029184 128 := verified_hot (by decide +kernel)
private theorem interval1029312 : Range fixed 1029312 128 := verified_hot (by decide +kernel)

theorem page1002 : Range fixed 1028416 1024 :=
  (((interval1028416.append interval1028544).append (interval1028672.append interval1028800)).append ((interval1028928.append interval1029056).append (interval1029184.append interval1029312)))

end Sic4.Anchor.Replay.GraphTrace
