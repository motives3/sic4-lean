import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 270657 through 271680. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval270656 : Range fixed 270656 128 := verified_hot (by decide +kernel)
private theorem interval270784 : Range fixed 270784 128 := verified_hot (by decide +kernel)
private theorem interval270912 : Range fixed 270912 128 := verified_hot (by decide +kernel)
private theorem interval271040 : Range fixed 271040 128 := verified_hot (by decide +kernel)
private theorem interval271168 : Range fixed 271168 128 := verified_hot (by decide +kernel)
private theorem interval271296 : Range fixed 271296 128 := verified_hot (by decide +kernel)
private theorem interval271424 : Range fixed 271424 128 := verified_hot (by decide +kernel)
private theorem interval271552 : Range fixed 271552 128 := verified_hot (by decide +kernel)

theorem page262 : Range fixed 270656 1024 :=
  (((interval270656.append interval270784).append (interval270912.append interval271040)).append ((interval271168.append interval271296).append (interval271424.append interval271552)))

end Sic4.Anchor.Replay.GraphTrace
