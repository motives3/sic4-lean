import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 706881 through 707904. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval706880 : Range fixed 706880 128 := verified_hot (by decide +kernel)
private theorem interval707008 : Range fixed 707008 128 := verified_hot (by decide +kernel)
private theorem interval707136 : Range fixed 707136 128 := verified_hot (by decide +kernel)
private theorem interval707264 : Range fixed 707264 128 := verified_hot (by decide +kernel)
private theorem interval707392 : Range fixed 707392 128 := verified_hot (by decide +kernel)
private theorem interval707520 : Range fixed 707520 128 := verified_hot (by decide +kernel)
private theorem interval707648 : Range fixed 707648 128 := verified_hot (by decide +kernel)
private theorem interval707776 : Range fixed 707776 128 := verified_hot (by decide +kernel)

theorem page688 : Range fixed 706880 1024 :=
  (((interval706880.append interval707008).append (interval707136.append interval707264)).append ((interval707392.append interval707520).append (interval707648.append interval707776)))

end Sic4.Anchor.Replay.GraphTrace
