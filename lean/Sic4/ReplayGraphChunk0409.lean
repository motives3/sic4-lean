import Sic4.ReplayGraphHot
import Sic4.ReplayGraphFixed

/-! Graph records 421185 through 422208. -/
namespace Sic4.Anchor.Replay.GraphTrace
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

private theorem interval421184 : Range fixed 421184 128 := verified_hot (by decide +kernel)
private theorem interval421312 : Range fixed 421312 128 := verified_hot (by decide +kernel)
private theorem interval421440 : Range fixed 421440 128 := verified_hot (by decide +kernel)
private theorem interval421568 : Range fixed 421568 128 := verified_hot (by decide +kernel)
private theorem interval421696 : Range fixed 421696 128 := verified_hot (by decide +kernel)
private theorem interval421824 : Range fixed 421824 128 := verified_hot (by decide +kernel)
private theorem interval421952 : Range fixed 421952 128 := verified_hot (by decide +kernel)
private theorem interval422080 : Range fixed 422080 128 := verified_hot (by decide +kernel)

theorem page409 : Range fixed 421184 1024 :=
  (((interval421184.append interval421312).append (interval421440.append interval421568)).append ((interval421696.append interval421824).append (interval421952.append interval422080)))

end Sic4.Anchor.Replay.GraphTrace
