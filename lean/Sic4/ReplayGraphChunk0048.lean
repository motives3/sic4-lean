import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 51521 through 52544. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval51520 : Range fixed 51520 128 := verified_hot (by decide +kernel)
private theorem interval51648 : Range fixed 51648 128 := verified_hot (by decide +kernel)
private theorem interval51776 : Range fixed 51776 128 := verified_hot (by decide +kernel)
private theorem interval51904 : Range fixed 51904 128 := verified_hot (by decide +kernel)
private theorem interval52032 : Range fixed 52032 128 := verified_hot (by decide +kernel)
private theorem interval52160 : Range fixed 52160 128 := verified_hot (by decide +kernel)
private theorem interval52288 : Range fixed 52288 128 := verified_hot (by decide +kernel)
private theorem interval52416 : Range fixed 52416 128 := verified_hot (by decide +kernel)

theorem page48 : Range fixed 51520 1024 :=
  (((interval51520.append interval51648).append (interval51776.append interval51904)).append ((interval52032.append interval52160).append (interval52288.append interval52416)))

end Sic4.Anchor.Replay.GraphTrace
