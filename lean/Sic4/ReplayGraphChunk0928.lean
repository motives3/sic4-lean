import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 952641 through 953664. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval952640 : Range fixed 952640 128 := verified_hot (by decide +kernel)
private theorem interval952768 : Range fixed 952768 128 := verified_hot (by decide +kernel)
private theorem interval952896 : Range fixed 952896 128 := verified_hot (by decide +kernel)
private theorem interval953024 : Range fixed 953024 128 := verified_hot (by decide +kernel)
private theorem interval953152 : Range fixed 953152 128 := verified_hot (by decide +kernel)
private theorem interval953280 : Range fixed 953280 128 := verified_hot (by decide +kernel)
private theorem interval953408 : Range fixed 953408 128 := verified_hot (by decide +kernel)
private theorem interval953536 : Range fixed 953536 128 := verified_hot (by decide +kernel)

theorem page928 : Range fixed 952640 1024 :=
  (((interval952640.append interval952768).append (interval952896.append interval953024)).append ((interval953152.append interval953280).append (interval953408.append interval953536)))

end Sic4.Anchor.Replay.GraphTrace
