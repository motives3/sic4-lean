import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 322881 through 323904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval322880 : Range fixed 322880 128 := verified_hot (by decide +kernel)
private theorem interval323008 : Range fixed 323008 128 := verified_hot (by decide +kernel)
private theorem interval323136 : Range fixed 323136 128 := verified_hot (by decide +kernel)
private theorem interval323264 : Range fixed 323264 128 := verified_hot (by decide +kernel)
private theorem interval323392 : Range fixed 323392 128 := verified_hot (by decide +kernel)
private theorem interval323520 : Range fixed 323520 128 := verified_hot (by decide +kernel)
private theorem interval323648 : Range fixed 323648 128 := verified_hot (by decide +kernel)
private theorem interval323776 : Range fixed 323776 128 := verified_hot (by decide +kernel)

theorem page313 : Range fixed 322880 1024 :=
  (((interval322880.append interval323008).append (interval323136.append interval323264)).append ((interval323392.append interval323520).append (interval323648.append interval323776)))

end Sic4.Anchor.Replay.GraphTrace
