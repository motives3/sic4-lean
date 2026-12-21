import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 723265 through 724288. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval723264 : Range fixed 723264 128 := verified_hot (by decide +kernel)
private theorem interval723392 : Range fixed 723392 128 := verified_hot (by decide +kernel)
private theorem interval723520 : Range fixed 723520 128 := verified_hot (by decide +kernel)
private theorem interval723648 : Range fixed 723648 128 := verified_hot (by decide +kernel)
private theorem interval723776 : Range fixed 723776 128 := verified_hot (by decide +kernel)
private theorem interval723904 : Range fixed 723904 128 := verified_hot (by decide +kernel)
private theorem interval724032 : Range fixed 724032 128 := verified_hot (by decide +kernel)
private theorem interval724160 : Range fixed 724160 128 := verified_hot (by decide +kernel)

theorem page704 : Range fixed 723264 1024 :=
  (((interval723264.append interval723392).append (interval723520.append interval723648)).append ((interval723776.append interval723904).append (interval724032.append interval724160)))

end Sic4.Anchor.Replay.GraphTrace
