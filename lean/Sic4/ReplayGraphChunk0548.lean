import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 563521 through 564544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval563520 : Range fixed 563520 128 := verified_hot (by decide +kernel)
private theorem interval563648 : Range fixed 563648 128 := verified_hot (by decide +kernel)
private theorem interval563776 : Range fixed 563776 128 := verified_hot (by decide +kernel)
private theorem interval563904 : Range fixed 563904 128 := verified_hot (by decide +kernel)
private theorem interval564032 : Range fixed 564032 128 := verified_hot (by decide +kernel)
private theorem interval564160 : Range fixed 564160 128 := verified_hot (by decide +kernel)
private theorem interval564288 : Range fixed 564288 128 := verified_hot (by decide +kernel)
private theorem interval564416 : Range fixed 564416 128 := verified_hot (by decide +kernel)

theorem page548 : Range fixed 563520 1024 :=
  (((interval563520.append interval563648).append (interval563776.append interval563904)).append ((interval564032.append interval564160).append (interval564288.append interval564416)))

end Sic4.Anchor.Replay.GraphTrace
