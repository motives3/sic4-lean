import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 578881 through 579904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval578880 : Range fixed 578880 128 := verified_hot (by decide +kernel)
private theorem interval579008 : Range fixed 579008 128 := verified_hot (by decide +kernel)
private theorem interval579136 : Range fixed 579136 128 := verified_hot (by decide +kernel)
private theorem interval579264 : Range fixed 579264 128 := verified_hot (by decide +kernel)
private theorem interval579392 : Range fixed 579392 128 := verified_hot (by decide +kernel)
private theorem interval579520 : Range fixed 579520 128 := verified_hot (by decide +kernel)
private theorem interval579648 : Range fixed 579648 128 := verified_hot (by decide +kernel)
private theorem interval579776 : Range fixed 579776 128 := verified_hot (by decide +kernel)

theorem page563 : Range fixed 578880 1024 :=
  (((interval578880.append interval579008).append (interval579136.append interval579264)).append ((interval579392.append interval579520).append (interval579648.append interval579776)))

end Sic4.Anchor.Replay.GraphTrace
