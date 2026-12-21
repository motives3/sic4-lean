import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 580929 through 581952. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval580928 : Range fixed 580928 128 := verified_hot (by decide +kernel)
private theorem interval581056 : Range fixed 581056 128 := verified_hot (by decide +kernel)
private theorem interval581184 : Range fixed 581184 128 := verified_hot (by decide +kernel)
private theorem interval581312 : Range fixed 581312 128 := verified_hot (by decide +kernel)
private theorem interval581440 : Range fixed 581440 128 := verified_hot (by decide +kernel)
private theorem interval581568 : Range fixed 581568 128 := verified_hot (by decide +kernel)
private theorem interval581696 : Range fixed 581696 128 := verified_hot (by decide +kernel)
private theorem interval581824 : Range fixed 581824 128 := verified_hot (by decide +kernel)

theorem page565 : Range fixed 580928 1024 :=
  (((interval580928.append interval581056).append (interval581184.append interval581312)).append ((interval581440.append interval581568).append (interval581696.append interval581824)))

end Sic4.Anchor.Replay.GraphTrace
