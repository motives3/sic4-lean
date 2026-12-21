import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 164161 through 165184. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval164160 : Range fixed 164160 128 := verified_hot (by decide +kernel)
private theorem interval164288 : Range fixed 164288 128 := verified_hot (by decide +kernel)
private theorem interval164416 : Range fixed 164416 128 := verified_hot (by decide +kernel)
private theorem interval164544 : Range fixed 164544 128 := verified_hot (by decide +kernel)
private theorem interval164672 : Range fixed 164672 128 := verified_hot (by decide +kernel)
private theorem interval164800 : Range fixed 164800 128 := verified_hot (by decide +kernel)
private theorem interval164928 : Range fixed 164928 128 := verified_hot (by decide +kernel)
private theorem interval165056 : Range fixed 165056 128 := verified_hot (by decide +kernel)

theorem page158 : Range fixed 164160 1024 :=
  (((interval164160.append interval164288).append (interval164416.append interval164544)).append ((interval164672.append interval164800).append (interval164928.append interval165056)))

end Sic4.Anchor.Replay.GraphTrace
