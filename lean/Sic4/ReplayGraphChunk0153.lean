import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 159041 through 160064. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval159040 : Range fixed 159040 128 := verified_hot (by decide +kernel)
private theorem interval159168 : Range fixed 159168 128 := verified_hot (by decide +kernel)
private theorem interval159296 : Range fixed 159296 128 := verified_hot (by decide +kernel)
private theorem interval159424 : Range fixed 159424 128 := verified_hot (by decide +kernel)
private theorem interval159552 : Range fixed 159552 128 := verified_hot (by decide +kernel)
private theorem interval159680 : Range fixed 159680 128 := verified_hot (by decide +kernel)
private theorem interval159808 : Range fixed 159808 128 := verified_hot (by decide +kernel)
private theorem interval159936 : Range fixed 159936 128 := verified_hot (by decide +kernel)

theorem page153 : Range fixed 159040 1024 :=
  (((interval159040.append interval159168).append (interval159296.append interval159424)).append ((interval159552.append interval159680).append (interval159808.append interval159936)))

end Sic4.Anchor.Replay.GraphTrace
