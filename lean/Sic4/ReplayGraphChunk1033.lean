import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 1060161 through 1061184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval1060160 : Range fixed 1060160 128 := verified_hot (by decide +kernel)
private theorem interval1060288 : Range fixed 1060288 128 := verified_hot (by decide +kernel)
private theorem interval1060416 : Range fixed 1060416 128 := verified_hot (by decide +kernel)
private theorem interval1060544 : Range fixed 1060544 128 := verified_hot (by decide +kernel)
private theorem interval1060672 : Range fixed 1060672 128 := verified_hot (by decide +kernel)
private theorem interval1060800 : Range fixed 1060800 128 := verified_hot (by decide +kernel)
private theorem interval1060928 : Range fixed 1060928 128 := verified_hot (by decide +kernel)
private theorem interval1061056 : Range fixed 1061056 128 := verified_hot (by decide +kernel)

theorem page1033 : Range fixed 1060160 1024 :=
  (((interval1060160.append interval1060288).append (interval1060416.append interval1060544)).append ((interval1060672.append interval1060800).append (interval1060928.append interval1061056)))

end Sic4.Anchor.Replay.GraphTrace
