import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 574785 through 575808. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval574784 : Range fixed 574784 128 := verified_hot (by decide +kernel)
private theorem interval574912 : Range fixed 574912 128 := verified_hot (by decide +kernel)
private theorem interval575040 : Range fixed 575040 128 := verified_hot (by decide +kernel)
private theorem interval575168 : Range fixed 575168 128 := verified_hot (by decide +kernel)
private theorem interval575296 : Range fixed 575296 128 := verified_hot (by decide +kernel)
private theorem interval575424 : Range fixed 575424 128 := verified_hot (by decide +kernel)
private theorem interval575552 : Range fixed 575552 128 := verified_hot (by decide +kernel)
private theorem interval575680 : Range fixed 575680 128 := verified_hot (by decide +kernel)

theorem page559 : Range fixed 574784 1024 :=
  (((interval574784.append interval574912).append (interval575040.append interval575168)).append ((interval575296.append interval575424).append (interval575552.append interval575680)))

end Sic4.Anchor.Replay.GraphTrace
