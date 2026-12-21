import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 962881 through 963904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval962880 : Range fixed 962880 128 := verified_hot (by decide +kernel)
private theorem interval963008 : Range fixed 963008 128 := verified_hot (by decide +kernel)
private theorem interval963136 : Range fixed 963136 128 := verified_hot (by decide +kernel)
private theorem interval963264 : Range fixed 963264 128 := verified_hot (by decide +kernel)
private theorem interval963392 : Range fixed 963392 128 := verified_hot (by decide +kernel)
private theorem interval963520 : Range fixed 963520 128 := verified_hot (by decide +kernel)
private theorem interval963648 : Range fixed 963648 128 := verified_hot (by decide +kernel)
private theorem interval963776 : Range fixed 963776 128 := verified_hot (by decide +kernel)

theorem page938 : Range fixed 962880 1024 :=
  (((interval962880.append interval963008).append (interval963136.append interval963264)).append ((interval963392.append interval963520).append (interval963648.append interval963776)))

end Sic4.Anchor.Replay.GraphTrace
