import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 883009 through 884032. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval883008 : Range fixed 883008 128 := verified_hot (by decide +kernel)
private theorem interval883136 : Range fixed 883136 128 := verified_hot (by decide +kernel)
private theorem interval883264 : Range fixed 883264 128 := verified_hot (by decide +kernel)
private theorem interval883392 : Range fixed 883392 128 := verified_hot (by decide +kernel)
private theorem interval883520 : Range fixed 883520 128 := verified_hot (by decide +kernel)
private theorem interval883648 : Range fixed 883648 128 := verified_hot (by decide +kernel)
private theorem interval883776 : Range fixed 883776 128 := verified_hot (by decide +kernel)
private theorem interval883904 : Range fixed 883904 128 := verified_hot (by decide +kernel)

theorem page860 : Range fixed 883008 1024 :=
  (((interval883008.append interval883136).append (interval883264.append interval883392)).append ((interval883520.append interval883648).append (interval883776.append interval883904)))

end Sic4.Anchor.Replay.GraphTrace
